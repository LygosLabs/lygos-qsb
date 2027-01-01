//! Register-resident, unrolled ARMv8 SHA-256 (`FEAT_SHA256`) hot loops for the CPU search.
//!
//! Keeps SHA-256 states in NEON `uint32x4_t` registers across the entire try pipeline
//! (`nonce_k -> outputs -> D_0/D_1 -> filter` for pins; `nonce_k -> w/v -> filter` for legacy
//! nonce; partial block -> `kw` suffix -> outer hash -> filter for legacy subsets), skips
//! pre-slot quads where the slot cannot reach, uses branchless `vqtbl2q_u8` for arbitrary
//! slot alignment, avoids stack spills by unrolling all 16 quads into named SSA registers,
//! and checks the top-32-bit filter directly from lane 0 before ever materialising `[u8; 32]`
//! digests.

#![cfg(all(target_arch = "aarch64", target_endian = "little"))]
#![allow(
    unsafe_code,
    reason = "ARMv8 NEON and SHA-256 intrinsics; only called after backend() confirmed ArmSha2"
)]
#![allow(
    clippy::indexing_slicing,
    reason = "fixed 2/3/4-lane, 16-word, and 64-word SHA-256 tables indexed by constant or checked bounds"
)]
#![allow(
    clippy::too_many_arguments,
    reason = "register-resident hot loops pass preloaded template parts without extra indirection"
)]

use std::arch::aarch64::{
    uint32x4_t, uint8x16_t, uint8x16x2_t, vaddq_u32, vdupq_n_u32, vgetq_lane_u32, vld1q_u32,
    vld1q_u8, vorrq_u32, vqtbl2q_u8, vreinterpretq_u32_u8, vreinterpretq_u8_u32, vrev32q_u8,
    vsetq_lane_u32, vsha256h2q_u32, vsha256hq_u32, vsha256su0q_u32, vsha256su1q_u32, vst1q_u32,
};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::fast::{EpochFast, Fast, Filter, Stage2, Suffix};
use crate::job::{
    unrank, Hit, Job, LegacyNonce, LegacySubset, PinsEpoch, PinsNonce, Template, Topology, Window,
    PUSH,
};
use crate::sha256::{state_bytes, Kw, IV, K256};
use zeroize::{Zeroize, Zeroizing};

#[inline]
const fn ssig0(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}

#[inline]
const fn ssig1(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}

/// A template pre-laid out for ARMv8 NEON/SHA-2: big-endian words for the up-to-2 slot blocks
/// plus `kw` schedules for any fixed blocks after them.
pub(crate) struct ArmFast {
    mid: [u32; 8],
    slot: usize,
    slot_len: usize,
    head_len: usize,
    head_words: [[u32; 16]; 2],
    kw: Vec<Kw>,
}

impl ArmFast {
    pub(crate) fn new(t: &Template) -> Option<Self> {
        let slot = t.slot as usize;
        if slot >= 64 || slot.saturating_add(32) > t.tail.len() {
            return None;
        }
        let mut tail = Zeroizing::new(t.tail.clone());
        // Clear the 32 slot bytes once so the hot splice can OR in the nonce/digest cleanly
        // even for decoded jobs whose serialized template carries nonzero bytes in the slot.
        tail[slot..slot + 32].fill(0);
        tail.push(0x80);
        while tail.len() % 64 != 56 {
            tail.push(0);
        }
        tail.extend_from_slice(&(u64::from(t.total) * 8).to_be_bytes());
        let (chunks, _) = tail.as_chunks::<64>();
        let var = (slot + 32).div_ceil(64).min(chunks.len());
        if var == 0 || var > 2 {
            return None;
        }
        let mut head_words = [[0u32; 16]; 2];
        for (dst, blk) in head_words.iter_mut().zip(chunks.iter().take(var)) {
            for (w, ch) in dst.iter_mut().zip(blk.as_chunks::<4>().0) {
                *w = u32::from_be_bytes(*ch);
            }
        }
        let kw: Vec<Kw> = chunks[var..].iter().map(crate::sha256::kw_of).collect();
        Some(Self {
            mid: t.mid,
            slot,
            slot_len: 32,
            head_len: var,
            head_words,
            kw,
        })
    }

    /// Mode 5 (`two-level` epoch) template with its 4-byte `nLockTime` slot at `pre.len() - 8`: folds
    /// `value[0..24]` and `value[28..32]` in once per epoch, advances `mid` past any leading constant block,
    /// and sets `slot_len = 4` so `skip_quads` skips up to 12 hardware SHA-2 rounds.
    pub(crate) fn new_epoch(t: &Template, value: &[u8; 32]) -> Option<Self> {
        let s = t.slot as usize;
        if s >= 64 || s.saturating_add(32) > t.tail.len() {
            return None;
        }
        let mut tail = Zeroizing::new(t.tail.clone());
        tail[s..s + 24].copy_from_slice(&value[..24]);
        tail[s + 24..s + 28].fill(0);
        tail[s + 28..s + 32].copy_from_slice(&value[28..32]);
        tail.push(0x80);
        while tail.len() % 64 != 56 {
            tail.push(0);
        }
        tail.extend_from_slice(&(u64::from(t.total) * 8).to_be_bytes());
        let (chunks, _) = tail.as_chunks::<64>();
        let lt_off = s + 24;
        let skip_blocks = (lt_off / 64).min(chunks.len());
        let mut mid = t.mid;
        for blk in &chunks[..skip_blocks] {
            crate::sha256::compress(&mut mid, blk);
        }
        let rem = &chunks[skip_blocks..];
        let slot = lt_off % 64;
        let var = (slot + 4).div_ceil(64).min(rem.len());
        if var == 0 || var > 2 {
            return None;
        }
        let mut head_words = [[0u32; 16]; 2];
        for (dst, blk) in head_words.iter_mut().zip(rem.iter().take(var)) {
            for (w, ch) in dst.iter_mut().zip(blk.as_chunks::<4>().0) {
                *w = u32::from_be_bytes(*ch);
            }
        }
        let kw: Vec<Kw> = rem[var..].iter().map(crate::sha256::kw_of).collect();
        Some(Self {
            mid,
            slot,
            slot_len: 4,
            head_len: var,
            head_words,
            kw,
        })
    }

    /// Build directly from a full BIP-143 preimage and a 4-byte mutable slot offset
    /// (e.g., `pre.len() - 8` for Mode-5 `nLockTime`, or `pre.len() - 44` for `0x81` `nSequence`).
    pub(crate) fn from_preimage_4byte(pre: &[u8], slot_off: usize) -> Option<Self> {
        if slot_off.saturating_add(4) > pre.len() {
            return None;
        }
        let mut buf = Zeroizing::new(pre.to_vec());
        buf[slot_off..slot_off + 4].fill(0);
        let total_bits = (pre.len() as u64).checked_mul(8)?;
        buf.push(0x80);
        while buf.len() % 64 != 56 {
            buf.push(0);
        }
        buf.extend_from_slice(&total_bits.to_be_bytes());
        let (chunks, _) = buf.as_chunks::<64>();
        let skip_blocks = (slot_off / 64).min(chunks.len());
        let mut mid = IV;
        for blk in &chunks[..skip_blocks] {
            crate::sha256::compress(&mut mid, blk);
        }
        let rem = &chunks[skip_blocks..];
        let slot = slot_off % 64;
        let var = (slot + 4).div_ceil(64).min(rem.len());
        if var == 0 || var > 2 {
            return None;
        }
        let mut head_words = [[0u32; 16]; 2];
        for (dst, blk) in head_words.iter_mut().zip(rem.iter().take(var)) {
            for (w, ch) in dst.iter_mut().zip(blk.as_chunks::<4>().0) {
                *w = u32::from_be_bytes(*ch);
            }
        }
        let kw: Vec<Kw> = rem[var..].iter().map(crate::sha256::kw_of).collect();
        Some(Self {
            mid,
            slot,
            slot_len: 4,
            head_len: var,
            head_words,
            kw,
        })
    }

    /// Whether this template matches the Dual-52 layout (`slot == 44`, `slot_len == 4`,
    /// `head_len == 1`, `kw.is_empty()`): 4-byte aligned `nLockTime` in word 11 of a single block.
    #[inline]
    pub(crate) fn is_dual52(&self) -> bool {
        self.slot == 44 && self.slot_len == 4 && self.head_len == 1 && self.kw.is_empty()
    }

    /// Whether this template matches the `0x81` `nSequence` layout (`slot == 8`, `slot_len == 4`,
    /// `head_len == 1`, `kw.is_empty()`): 4-byte aligned `nSequence` in word 2 of a single block.
    #[inline]
    pub(crate) fn is_dual8(&self) -> bool {
        self.slot == 8 && self.slot_len == 4 && self.head_len == 1 && self.kw.is_empty()
    }

    /// Evaluate a single 4-byte LE value (for secondary gates / cold verification).
    #[target_feature(enable = "neon,sha2")]
    pub(crate) unsafe fn digest_one(&self, val_le: [u8; 4]) -> [u8; 32] {
        let kp = K256.as_ptr();
        let outer = OuterPre::new(kp);
        let tp = TplPre::new(self, kp);
        let zero = vdupq_n_u32(0);
        let v = (vsetq_lane_u32::<0>(u32::from_be_bytes(val_le), zero), zero);
        let out = tp.digest_2x(kp, &outer, [v, v]);
        state_to_bytes(out[0].0, out[0].1)
    }

    /// Scan `k in [a, b)` for a star pair `(d_tight, d_hub)` where `val(k) = ((k as u32) ^ xor_mask) | or_mask`,
    /// filtering with Stage-1 (`filter`), optional Stage-2 (`stage2`), and optional secondary gate (`sec_gate`)
    /// before recomputing full digests and invoking `on_hit`. Returns tries scanned.
    #[target_feature(enable = "neon,sha2")]
    pub(crate) unsafe fn scan_pair_4byte<F>(
        d_tight: &Self,
        d_hub: &Self,
        filter: &Filter,
        stage2: Option<(&Stage2, u32)>,
        sec_gate: Option<(&Self, u32)>,
        xor_mask: u32,
        or_mask: u32,
        a: u64,
        b: u64,
        best_k: &AtomicU64,
        on_hit: F,
    ) -> u64
    where
        F: FnMut(u64, [u8; 4], [u8; 32], [u8; 32]) -> bool,
    {
        if d_tight.is_dual52() && d_hub.is_dual52() {
            return Self::scan_pair_dual52_4x(
                d_tight, d_hub, filter, stage2, sec_gate, xor_mask, or_mask, a, b, best_k, on_hit,
            );
        }
        if d_tight.is_dual8() && d_hub.is_dual8() {
            return Self::scan_pair_dual8_4x(
                d_tight, d_hub, filter, stage2, sec_gate, xor_mask, or_mask, a, b, best_k, on_hit,
            );
        }
        Self::scan_pair_generic_2x(
            d_tight, d_hub, filter, stage2, sec_gate, xor_mask, or_mask, a, b, best_k, on_hit,
        )
    }

    #[cold]
    #[inline(never)]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn verify_pair_hit<F>(
        kp: *const u32,
        outer: &OuterPre,
        d_tight: &Self,
        d_hub: &Self,
        stage2: Option<(&Stage2, u32)>,
        sec_pre: Option<(&TplPre<'_>, u32)>,
        k: u64,
        val_u32: u32,
        tight_top: u32,
        hub_top: u32,
        on_hit: &mut F,
    ) -> bool
    where
        F: FnMut(u64, [u8; 4], [u8; 32], [u8; 32]) -> bool,
    {
        if let Some((s2, rad0)) = stage2 {
            if !s2.pass(rad0, hub_top, tight_top) {
                return false;
            }
            if let Some((sp, rad1)) = sec_pre {
                let zero = vdupq_n_u32(0);
                let v = (vsetq_lane_u32::<0>(val_u32.swap_bytes(), zero), zero);
                let zs = sp.digest_2x(kp, outer, [v, v]);
                let sec_top = vgetq_lane_u32::<0>(zs[0].0);
                if !s2.pass(rad1, hub_top, sec_top) {
                    return false;
                }
            }
        }
        let le = val_u32.to_le_bytes();
        let ztb = d_tight.digest_one(le);
        let zhb = d_hub.digest_one(le);
        on_hit(k, le, ztb, zhb)
    }

    #[inline(never)]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn scan_pair_dual52_4x<F>(
        d_tight: &Self,
        d_hub: &Self,
        filter: &Filter,
        stage2: Option<(&Stage2, u32)>,
        sec_gate: Option<(&Self, u32)>,
        xor_mask: u32,
        or_mask: u32,
        a: u64,
        mut b: u64,
        best_k: &AtomicU64,
        mut on_hit: F,
    ) -> u64
    where
        F: FnMut(u64, [u8; 4], [u8; 32], [u8; 32]) -> bool,
    {
        let kp = K256.as_ptr();
        let outer = OuterPre::new(kp);
        let dtp = ArmDual52Pre::new(d_tight, kp);
        let dhp = ArmDual52Pre::new(d_hub, kp);
        let sec_tpl = sec_gate.map(|(ds, rad1)| (TplPre::new(ds, kp), rad1));
        let sec_ref = sec_tpl.as_ref().map(|(tp, rad1)| (tp, *rad1));
        let mut k = a;
        let mut scanned = 0u64;
        while k < b {
            if scanned.is_multiple_of(1 << 14) {
                let cap = best_k.load(Ordering::Relaxed);
                if k >= cap {
                    break;
                }
                b = b.min(cap);
            }
            let ks = [0u64, 1, 2, 3].map(|l| k.saturating_add(l));
            let vals = ks.map(|j| (u32::try_from(j).unwrap_or(u32::MAX) ^ xor_mask) | or_mask);
            let bes = vals.map(u32::swap_bytes);
            let zt = dtp.digest_top_4x(kp, &outer, bes);
            let zh = dhp.digest_top_4x(kp, &outer, bes);
            for l in 0..4usize {
                if ks[l] >= b {
                    break;
                }
                scanned += 1;
                if filter.pass_top32(zh[l], zt[l])
                    && Self::verify_pair_hit(
                        kp,
                        &outer,
                        d_tight,
                        d_hub,
                        stage2,
                        sec_ref,
                        ks[l],
                        vals[l],
                        zt[l],
                        zh[l],
                        &mut on_hit,
                    )
                {
                    return scanned;
                }
            }
            k = k.saturating_add(4);
        }
        scanned
    }

    #[inline(never)]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn scan_pair_dual8_4x<F>(
        d_tight: &Self,
        d_hub: &Self,
        filter: &Filter,
        stage2: Option<(&Stage2, u32)>,
        sec_gate: Option<(&Self, u32)>,
        xor_mask: u32,
        or_mask: u32,
        a: u64,
        mut b: u64,
        best_k: &AtomicU64,
        mut on_hit: F,
    ) -> u64
    where
        F: FnMut(u64, [u8; 4], [u8; 32], [u8; 32]) -> bool,
    {
        let kp = K256.as_ptr();
        let outer = OuterPre::new(kp);
        let dtp = ArmDual8Pre::new(d_tight, kp);
        let dhp = ArmDual8Pre::new(d_hub, kp);
        let sec_tpl = sec_gate.map(|(ds, rad1)| (TplPre::new(ds, kp), rad1));
        let sec_ref = sec_tpl.as_ref().map(|(tp, rad1)| (tp, *rad1));
        let mut k = a;
        let mut scanned = 0u64;
        while k < b {
            if scanned.is_multiple_of(1 << 14) {
                let cap = best_k.load(Ordering::Relaxed);
                if k >= cap {
                    break;
                }
                b = b.min(cap);
            }
            let ks = [0u64, 1, 2, 3].map(|l| k.saturating_add(l));
            let vals = ks.map(|j| (u32::try_from(j).unwrap_or(u32::MAX) ^ xor_mask) | or_mask);
            let bes = vals.map(u32::swap_bytes);
            let zt = dtp.digest_top_4x(kp, &outer, bes);
            let zh = dhp.digest_top_4x(kp, &outer, bes);
            for l in 0..4usize {
                if ks[l] >= b {
                    break;
                }
                scanned += 1;
                if filter.pass_top32(zh[l], zt[l])
                    && Self::verify_pair_hit(
                        kp,
                        &outer,
                        d_tight,
                        d_hub,
                        stage2,
                        sec_ref,
                        ks[l],
                        vals[l],
                        zt[l],
                        zh[l],
                        &mut on_hit,
                    )
                {
                    return scanned;
                }
            }
            k = k.saturating_add(4);
        }
        scanned
    }

    #[inline(never)]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn scan_pair_generic_2x<F>(
        d_tight: &Self,
        d_hub: &Self,
        filter: &Filter,
        stage2: Option<(&Stage2, u32)>,
        sec_gate: Option<(&Self, u32)>,
        xor_mask: u32,
        or_mask: u32,
        a: u64,
        mut b: u64,
        best_k: &AtomicU64,
        mut on_hit: F,
    ) -> u64
    where
        F: FnMut(u64, [u8; 4], [u8; 32], [u8; 32]) -> bool,
    {
        let kp = K256.as_ptr();
        let outer = OuterPre::new(kp);
        let dtp = TplPre::new(d_tight, kp);
        let dhp = TplPre::new(d_hub, kp);
        let sec_tpl = sec_gate.map(|(ds, rad1)| (TplPre::new(ds, kp), rad1));
        let zero = vdupq_n_u32(0);
        let mut k = a;
        let mut scanned = 0u64;
        while k < b {
            if scanned.is_multiple_of(1 << 14) {
                let cap = best_k.load(Ordering::Relaxed);
                if k >= cap {
                    break;
                }
                b = b.min(cap);
            }
            let k0 = k;
            let k1 = k.saturating_add(1);
            let v0 = (u32::try_from(k0).unwrap_or(u32::MAX) ^ xor_mask) | or_mask;
            let v1 = (u32::try_from(k1).unwrap_or(u32::MAX) ^ xor_mask) | or_mask;
            let vals = [
                (vsetq_lane_u32::<0>(v0.swap_bytes(), zero), zero),
                (vsetq_lane_u32::<0>(v1.swap_bytes(), zero), zero),
            ];
            let zt = dtp.digest_2x(kp, &outer, vals);
            let zh = dhp.digest_2x(kp, &outer, vals);
            for (l, (kl, vl)) in [(k0, v0), (k1, v1)].into_iter().enumerate() {
                if kl >= b {
                    break;
                }
                scanned += 1;
                let tight_top = vgetq_lane_u32::<0>(zt[l].0);
                let hub_top = vgetq_lane_u32::<0>(zh[l].0);
                if filter.pass_top32(hub_top, tight_top) {
                    if let Some((s2, rad0)) = stage2 {
                        if !s2.pass(rad0, hub_top, tight_top) {
                            continue;
                        }
                        if let Some((ref sp, rad1)) = sec_tpl {
                            let zs = sp.digest_2x(kp, &outer, [vals[l], vals[l]]);
                            if !s2.pass(rad1, hub_top, vgetq_lane_u32::<0>(zs[0].0)) {
                                continue;
                            }
                        }
                    }
                    let ztb = state_to_bytes(zt[l].0, zt[l].1);
                    let zhb = state_to_bytes(zh[l].0, zh[l].1);
                    if on_hit(kl, vl.to_le_bytes(), ztb, zhb) {
                        return scanned;
                    }
                }
            }
            k = k.saturating_add(2);
        }
        scanned
    }
}

impl Drop for ArmFast {
    fn drop(&mut self) {
        self.mid.zeroize();
        self.head_words.zeroize();
        self.kw.zeroize();
    }
}

#[inline]
#[target_feature(enable = "neon,sha2")]
unsafe fn kq(k_ptr: *const u32, q: usize) -> uint32x4_t {
    vld1q_u32(k_ptr.add(4 * q))
}

#[inline]
#[target_feature(enable = "neon,sha2")]
unsafe fn state_to_bytes(abcd: uint32x4_t, efgh: uint32x4_t) -> [u8; 32] {
    let mut s = [0u32; 8];
    vst1q_u32(s.as_mut_ptr(), abcd);
    vst1q_u32(s.as_mut_ptr().add(4), efgh);
    state_bytes(&s)
}

/// One quad of rounds on one lane.
macro_rules! round_quad {
    ($a:expr, $e:expr, $wk:expr) => {{
        let prev = $a;
        $a = vsha256hq_u32($a, $e, $wk);
        $e = vsha256h2q_u32($e, prev, $wk);
    }};
}

/// One message schedule update on one lane.
macro_rules! sched_quad {
    ($m0:expr, $m1:expr, $m2:expr, $m3:expr) => {{
        $m0 = vsha256su1q_u32(vsha256su0q_u32($m0, $m1), $m2, $m3);
    }};
}

/// Unrolled quads 4..16 (rounds 16..63) for 2 lanes.
macro_rules! tail_quads_2x {
    (
        $kp:expr,
        $a0:expr, $e0:expr, $m00:expr, $m01:expr, $m02:expr, $m03:expr,
        $a1:expr, $e1:expr, $m10:expr, $m11:expr, $m12:expr, $m13:expr
    ) => {{
        macro_rules! step_sched {
            ($q:expr, $u0:expr, $v0:expr, $x0:expr, $y0:expr, $u1:expr, $v1:expr, $x1:expr, $y1:expr) => {{
                let k = kq($kp, $q);
                let wk0 = vaddq_u32($u0, k);
                let wk1 = vaddq_u32($u1, k);
                round_quad!($a0, $e0, wk0);
                round_quad!($a1, $e1, wk1);
                sched_quad!($u0, $v0, $x0, $y0);
                sched_quad!($u1, $v1, $x1, $y1);
            }};
        }
        macro_rules! step_only {
            ($q:expr, $u0:expr, $u1:expr) => {{
                let k = kq($kp, $q);
                let wk0 = vaddq_u32($u0, k);
                let wk1 = vaddq_u32($u1, k);
                round_quad!($a0, $e0, wk0);
                round_quad!($a1, $e1, wk1);
            }};
        }
        step_sched!(4, $m00, $m01, $m02, $m03, $m10, $m11, $m12, $m13);
        step_sched!(5, $m01, $m02, $m03, $m00, $m11, $m12, $m13, $m10);
        step_sched!(6, $m02, $m03, $m00, $m01, $m12, $m13, $m10, $m11);
        step_sched!(7, $m03, $m00, $m01, $m02, $m13, $m10, $m11, $m12);
        step_sched!(8, $m00, $m01, $m02, $m03, $m10, $m11, $m12, $m13);
        step_sched!(9, $m01, $m02, $m03, $m00, $m11, $m12, $m13, $m10);
        step_sched!(10, $m02, $m03, $m00, $m01, $m12, $m13, $m10, $m11);
        step_sched!(11, $m03, $m00, $m01, $m02, $m13, $m10, $m11, $m12);
        step_only!(12, $m00, $m10);
        step_only!(13, $m01, $m11);
        step_only!(14, $m02, $m12);
        step_only!(15, $m03, $m13);
    }};
}

/// Unrolled quads 4..14 (rounds 16..59) for 4 interleaved lanes (28/32 NEON registers, zero spills).
/// Saturates 2- and 3-pipe ARMv8 SHA-2 execution units across quads 12..15 where no SU0/SU1 runs.
macro_rules! tail_quads_4x_4_14 {
    (
        $kp:expr,
        $a0:expr, $e0:expr, $m00:expr, $m01:expr, $m02:expr, $m03:expr,
        $a1:expr, $e1:expr, $m10:expr, $m11:expr, $m12:expr, $m13:expr,
        $a2:expr, $e2:expr, $m20:expr, $m21:expr, $m22:expr, $m23:expr,
        $a3:expr, $e3:expr, $m30:expr, $m31:expr, $m32:expr, $m33:expr
    ) => {{
        macro_rules! step_sched {
            ($q:expr, $u0:expr, $v0:expr, $x0:expr, $y0:expr, $u1:expr, $v1:expr, $x1:expr, $y1:expr, $u2:expr, $v2:expr, $x2:expr, $y2:expr, $u3:expr, $v3:expr, $x3:expr, $y3:expr) => {{
                let k = kq($kp, $q);
                let wk0 = vaddq_u32($u0, k);
                let wk1 = vaddq_u32($u1, k);
                round_quad!($a0, $e0, wk0);
                round_quad!($a1, $e1, wk1);
                let wk2 = vaddq_u32($u2, k);
                let wk3 = vaddq_u32($u3, k);
                round_quad!($a2, $e2, wk2);
                round_quad!($a3, $e3, wk3);
                sched_quad!($u0, $v0, $x0, $y0);
                sched_quad!($u1, $v1, $x1, $y1);
                sched_quad!($u2, $v2, $x2, $y2);
                sched_quad!($u3, $v3, $x3, $y3);
            }};
        }
        macro_rules! step_only {
            ($q:expr, $u0:expr, $u1:expr, $u2:expr, $u3:expr) => {{
                let k = kq($kp, $q);
                let wk0 = vaddq_u32($u0, k);
                let wk1 = vaddq_u32($u1, k);
                round_quad!($a0, $e0, wk0);
                round_quad!($a1, $e1, wk1);
                let wk2 = vaddq_u32($u2, k);
                let wk3 = vaddq_u32($u3, k);
                round_quad!($a2, $e2, wk2);
                round_quad!($a3, $e3, wk3);
            }};
        }
        step_sched!(
            4, $m00, $m01, $m02, $m03, $m10, $m11, $m12, $m13, $m20, $m21, $m22, $m23, $m30, $m31,
            $m32, $m33
        );
        step_sched!(
            5, $m01, $m02, $m03, $m00, $m11, $m12, $m13, $m10, $m21, $m22, $m23, $m20, $m31, $m32,
            $m33, $m30
        );
        step_sched!(
            6, $m02, $m03, $m00, $m01, $m12, $m13, $m10, $m11, $m22, $m23, $m20, $m21, $m32, $m33,
            $m30, $m31
        );
        step_sched!(
            7, $m03, $m00, $m01, $m02, $m13, $m10, $m11, $m12, $m23, $m20, $m21, $m22, $m33, $m30,
            $m31, $m32
        );
        step_sched!(
            8, $m00, $m01, $m02, $m03, $m10, $m11, $m12, $m13, $m20, $m21, $m22, $m23, $m30, $m31,
            $m32, $m33
        );
        step_sched!(
            9, $m01, $m02, $m03, $m00, $m11, $m12, $m13, $m10, $m21, $m22, $m23, $m20, $m31, $m32,
            $m33, $m30
        );
        step_sched!(
            10, $m02, $m03, $m00, $m01, $m12, $m13, $m10, $m11, $m22, $m23, $m20, $m21, $m32, $m33,
            $m30, $m31
        );
        step_sched!(
            11, $m03, $m00, $m01, $m02, $m13, $m10, $m11, $m12, $m23, $m20, $m21, $m22, $m33, $m30,
            $m31, $m32
        );
        step_only!(12, $m00, $m10, $m20, $m30);
        step_only!(13, $m01, $m11, $m21, $m31);
        step_only!(14, $m02, $m12, $m22, $m32);
    }};
}

/// Unrolled quads 4..16 (rounds 16..63) for 4 interleaved lanes (full `a` and `e` state).
macro_rules! tail_quads_4x {
    (
        $kp:expr,
        $a0:expr, $e0:expr, $m00:expr, $m01:expr, $m02:expr, $m03:expr,
        $a1:expr, $e1:expr, $m10:expr, $m11:expr, $m12:expr, $m13:expr,
        $a2:expr, $e2:expr, $m20:expr, $m21:expr, $m22:expr, $m23:expr,
        $a3:expr, $e3:expr, $m30:expr, $m31:expr, $m32:expr, $m33:expr
    ) => {{
        tail_quads_4x_4_14!(
            $kp, $a0, $e0, $m00, $m01, $m02, $m03, $a1, $e1, $m10, $m11, $m12, $m13, $a2, $e2,
            $m20, $m21, $m22, $m23, $a3, $e3, $m30, $m31, $m32, $m33
        );
        let k15 = kq($kp, 15);
        round_quad!($a0, $e0, vaddq_u32($m03, k15));
        round_quad!($a1, $e1, vaddq_u32($m13, k15));
        round_quad!($a2, $e2, vaddq_u32($m23, k15));
        round_quad!($a3, $e3, vaddq_u32($m33, k15));
    }};
}

/// Seed-derived precomputed state for `nonce_k = SHA-256(seed || LE64(k))`, stored in an
/// explicitly zeroizing stack buffer.
///
/// Built in a dedicated `#[inline(never)]` helper after template setup (so raw `seed0` never
/// spills to the worker stack) and read via volatile 16-byte loads inside `nonces_2x` (so LLVM
/// cannot hoist or spill `seed1` / `su0_01` into an unwiped compiler spill slot across template
/// hashes or cold verification calls).
#[repr(C, align(16))]
struct NoncePreMem {
    pre_a: [u32; 4],
    pre_e: [u32; 4],
    seed1: [u32; 4],
    su0_01: [u32; 4],
}

impl Drop for NoncePreMem {
    fn drop(&mut self) {
        self.pre_a.zeroize();
        self.pre_e.zeroize();
        self.seed1.zeroize();
        self.su0_01.zeroize();
    }
}

#[inline]
#[target_feature(enable = "neon,sha2")]
unsafe fn load_volatile_q(words: &[u32; 4]) -> uint32x4_t {
    std::ptr::read_volatile(words.as_ptr().cast::<uint32x4_t>())
}

impl NoncePreMem {
    #[inline]
    const fn zeroed() -> Self {
        Self {
            pre_a: [0; 4],
            pre_e: [0; 4],
            seed1: [0; 4],
            su0_01: [0; 4],
        }
    }

    /// Computes `(pre_a, pre_e, seed1, su0_01)` into `out` using only volatile NEON registers so
    /// neither raw `seed0` nor any seed-derived temporary is ever spilled onto the stack.
    #[inline(never)]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn build(seed: &[u8; 32], kp: *const u32, out: &mut Self) {
        let iv_a = vld1q_u32(IV.as_ptr());
        let iv_e = vld1q_u32(IV.as_ptr().add(4));
        let seed0 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(seed.as_ptr())));
        let seed1 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(seed.as_ptr().add(16))));
        let mut a = iv_a;
        let mut e = iv_e;
        round_quad!(a, e, vaddq_u32(seed0, kq(kp, 0)));
        round_quad!(a, e, vaddq_u32(seed1, kq(kp, 1)));
        let su0_01 = vsha256su0q_u32(seed0, seed1);
        vst1q_u32(out.pre_a.as_mut_ptr(), a);
        vst1q_u32(out.pre_e.as_mut_ptr(), e);
        vst1q_u32(out.seed1.as_mut_ptr(), seed1);
        vst1q_u32(out.su0_01.as_mut_ptr(), su0_01);
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn m2(k: u64) -> uint32x4_t {
        let b = k.to_le_bytes();
        let w8 = u32::from_be_bytes([b[0], b[1], b[2], b[3]]);
        let w9 = u32::from_be_bytes([b[4], b[5], b[6], b[7]]);
        let v = vdupq_n_u32(0);
        let v = vsetq_lane_u32::<0>(w8, v);
        let v = vsetq_lane_u32::<1>(w9, v);
        vsetq_lane_u32::<2>(0x8000_0000, v)
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn nonces_2x(
        &self,
        kp: *const u32,
        iv_a: uint32x4_t,
        iv_e: uint32x4_t,
        m3: uint32x4_t,
        wk3: uint32x4_t,
        k0: u64,
        k1: u64,
    ) -> [(uint32x4_t, uint32x4_t); 2] {
        let pre_a = load_volatile_q(&self.pre_a);
        let pre_e = load_volatile_q(&self.pre_e);
        let seed1 = load_volatile_q(&self.seed1);
        let su0_01 = load_volatile_q(&self.su0_01);
        let (mut a0, mut e0) = (pre_a, pre_e);
        let (mut a1, mut e1) = (pre_a, pre_e);
        let mut m02 = Self::m2(k0);
        let mut m12 = Self::m2(k1);
        let mut m00 = vsha256su1q_u32(su0_01, m02, m3);
        let mut m10 = vsha256su1q_u32(su0_01, m12, m3);
        let mut m01 = vsha256su1q_u32(vsha256su0q_u32(seed1, m02), m3, m00);
        let mut m11 = vsha256su1q_u32(vsha256su0q_u32(seed1, m12), m3, m10);
        let k2 = kq(kp, 2);
        round_quad!(a0, e0, vaddq_u32(m02, k2));
        round_quad!(a1, e1, vaddq_u32(m12, k2));
        sched_quad!(m02, m3, m00, m01);
        sched_quad!(m12, m3, m10, m11);
        round_quad!(a0, e0, wk3);
        round_quad!(a1, e1, wk3);
        let mut m03 = vsha256su1q_u32(vsha256su0q_u32(m3, m00), m01, m02);
        let mut m13 = vsha256su1q_u32(vsha256su0q_u32(m3, m10), m11, m12);
        tail_quads_2x!(kp, a0, e0, m00, m01, m02, m03, a1, e1, m10, m11, m12, m13);
        [
            (vaddq_u32(a0, iv_a), vaddq_u32(e0, iv_e)),
            (vaddq_u32(a1, iv_a), vaddq_u32(e1, iv_e)),
        ]
    }
}

/// Precomputed constants for `sha256_of_32` directly from `(abcd, efgh)` registers.
struct OuterPre {
    iv_a: uint32x4_t,
    iv_e: uint32x4_t,
    m2: uint32x4_t,
    m3: uint32x4_t,
    wk2: uint32x4_t,
    wk3: uint32x4_t,
    su0_23: uint32x4_t,
    /// Quad 15 round constants with `IV[0]` pre-folded into lane 3 (`K256[63] + IV[0] = 0x307b5f59`)
    /// so `hash_top_4x` returns `H[0]` directly from `vsha256hq_u32` lane 0 with zero scalar post-adds.
    k15_top: uint32x4_t,
}

impl OuterPre {
    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn new(kp: *const u32) -> Self {
        let iv_a = vld1q_u32(IV.as_ptr());
        let iv_e = vld1q_u32(IV.as_ptr().add(4));
        let m2 = vsetq_lane_u32::<0>(0x8000_0000, vdupq_n_u32(0));
        let m3 = vsetq_lane_u32::<3>(256, vdupq_n_u32(0));
        let wk2 = vaddq_u32(m2, kq(kp, 2));
        let wk3 = vaddq_u32(m3, kq(kp, 3));
        let su0_23 = vsha256su0q_u32(m2, m3);
        let k15_top_arr = [K256[60], K256[61], K256[62], K256[63].wrapping_add(IV[0])];
        let k15_top = vld1q_u32(k15_top_arr.as_ptr());
        Self {
            iv_a,
            iv_e,
            m2,
            m3,
            wk2,
            wk3,
            su0_23,
            k15_top,
        }
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn hash_2x(
        &self,
        kp: *const u32,
        mut m00: uint32x4_t,
        mut m01: uint32x4_t,
        mut m10: uint32x4_t,
        mut m11: uint32x4_t,
    ) -> [(uint32x4_t, uint32x4_t); 2] {
        let (mut a0, mut e0) = (self.iv_a, self.iv_e);
        let (mut a1, mut e1) = (self.iv_a, self.iv_e);
        let k0 = kq(kp, 0);
        round_quad!(a0, e0, vaddq_u32(m00, k0));
        round_quad!(a1, e1, vaddq_u32(m10, k0));
        sched_quad!(m00, m01, self.m2, self.m3);
        sched_quad!(m10, m11, self.m2, self.m3);
        let k1 = kq(kp, 1);
        round_quad!(a0, e0, vaddq_u32(m01, k1));
        round_quad!(a1, e1, vaddq_u32(m11, k1));
        sched_quad!(m01, self.m2, self.m3, m00);
        sched_quad!(m11, self.m2, self.m3, m10);
        round_quad!(a0, e0, self.wk2);
        round_quad!(a1, e1, self.wk2);
        let mut m02 = vsha256su1q_u32(self.su0_23, m00, m01);
        let mut m12 = vsha256su1q_u32(self.su0_23, m10, m11);
        round_quad!(a0, e0, self.wk3);
        round_quad!(a1, e1, self.wk3);
        let mut m03 = vsha256su1q_u32(vsha256su0q_u32(self.m3, m00), m01, m02);
        let mut m13 = vsha256su1q_u32(vsha256su0q_u32(self.m3, m10), m11, m12);
        tail_quads_2x!(kp, a0, e0, m00, m01, m02, m03, a1, e1, m10, m11, m12, m13);
        [
            (vaddq_u32(a0, self.iv_a), vaddq_u32(e0, self.iv_e)),
            (vaddq_u32(a1, self.iv_a), vaddq_u32(e1, self.iv_e)),
        ]
    }

    /// 4-lane outer SHA-256 returning ONLY big-endian word 0 (`vgetq_lane_u32::<0>(a) + IV[0]`),
    /// skipping both vector end-adds on every lane.
    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn hash_top_4x(
        &self,
        kp: *const u32,
        mut m00: uint32x4_t,
        mut m01: uint32x4_t,
        mut m10: uint32x4_t,
        mut m11: uint32x4_t,
        mut m20: uint32x4_t,
        mut m21: uint32x4_t,
        mut m30: uint32x4_t,
        mut m31: uint32x4_t,
    ) -> [u32; 4] {
        let (mut a0, mut e0) = (self.iv_a, self.iv_e);
        let (mut a1, mut e1) = (self.iv_a, self.iv_e);
        let (mut a2, mut e2) = (self.iv_a, self.iv_e);
        let (mut a3, mut e3) = (self.iv_a, self.iv_e);
        let k0 = kq(kp, 0);
        round_quad!(a0, e0, vaddq_u32(m00, k0));
        round_quad!(a1, e1, vaddq_u32(m10, k0));
        round_quad!(a2, e2, vaddq_u32(m20, k0));
        round_quad!(a3, e3, vaddq_u32(m30, k0));
        sched_quad!(m00, m01, self.m2, self.m3);
        sched_quad!(m10, m11, self.m2, self.m3);
        sched_quad!(m20, m21, self.m2, self.m3);
        sched_quad!(m30, m31, self.m2, self.m3);
        let k1 = kq(kp, 1);
        round_quad!(a0, e0, vaddq_u32(m01, k1));
        round_quad!(a1, e1, vaddq_u32(m11, k1));
        round_quad!(a2, e2, vaddq_u32(m21, k1));
        round_quad!(a3, e3, vaddq_u32(m31, k1));
        sched_quad!(m01, self.m2, self.m3, m00);
        sched_quad!(m11, self.m2, self.m3, m10);
        sched_quad!(m21, self.m2, self.m3, m20);
        sched_quad!(m31, self.m2, self.m3, m30);
        round_quad!(a0, e0, self.wk2);
        round_quad!(a1, e1, self.wk2);
        round_quad!(a2, e2, self.wk2);
        round_quad!(a3, e3, self.wk2);
        let mut m02 = vsha256su1q_u32(self.su0_23, m00, m01);
        let mut m12 = vsha256su1q_u32(self.su0_23, m10, m11);
        let mut m22 = vsha256su1q_u32(self.su0_23, m20, m21);
        let mut m32 = vsha256su1q_u32(self.su0_23, m30, m31);
        round_quad!(a0, e0, self.wk3);
        round_quad!(a1, e1, self.wk3);
        round_quad!(a2, e2, self.wk3);
        round_quad!(a3, e3, self.wk3);
        let mut m03 = vsha256su1q_u32(vsha256su0q_u32(self.m3, m00), m01, m02);
        let mut m13 = vsha256su1q_u32(vsha256su0q_u32(self.m3, m10), m11, m12);
        let mut m23 = vsha256su1q_u32(vsha256su0q_u32(self.m3, m20), m21, m22);
        let mut m33 = vsha256su1q_u32(vsha256su0q_u32(self.m3, m30), m31, m32);
        tail_quads_4x_4_14!(
            kp, a0, e0, m00, m01, m02, m03, a1, e1, m10, m11, m12, m13, a2, e2, m20, m21, m22, m23,
            a3, e3, m30, m31, m32, m33
        );
        // Quad 15: only H[0] (lane 0 of `a`) is needed; `k15_top` pre-folds `K256[63] + IV[0]`,
        // skipping `vsha256h2q_u32` and all 4 scalar post-adds.
        let k15 = self.k15_top;
        a0 = vsha256hq_u32(a0, e0, vaddq_u32(m03, k15));
        a1 = vsha256hq_u32(a1, e1, vaddq_u32(m13, k15));
        a2 = vsha256hq_u32(a2, e2, vaddq_u32(m23, k15));
        a3 = vsha256hq_u32(a3, e3, vaddq_u32(m33, k15));
        [
            vgetq_lane_u32::<0>(a0),
            vgetq_lane_u32::<0>(a1),
            vgetq_lane_u32::<0>(a2),
            vgetq_lane_u32::<0>(a3),
        ]
    }
}

/// 4-lane Dual-8 (`slot == 8, slot_len == 4, head_len == 1, kw.is_empty()`) NEON state for
/// `0x81` `nSequence`: single-op `vsetq_lane_u32::<2>` splice, precomputed `wk1..wk3` and
/// `su0_12/su0_23`, and 28/32 register-resident 4-lane execution.
#[repr(C)]
struct ArmDual8Pre {
    mid_a: uint32x4_t,
    mid_e: uint32x4_t,
    b0_m0: uint32x4_t,
    b0_m1: uint32x4_t,
    b0_m2: uint32x4_t,
    b0_m3: uint32x4_t,
    wk1: uint32x4_t,
    wk2: uint32x4_t,
    wk3: uint32x4_t,
    su0_12: uint32x4_t,
    su0_23: uint32x4_t,
}

impl Drop for ArmDual8Pre {
    fn drop(&mut self) {
        // SAFETY: `ArmDual8Pre` is a plain-old-data `#[repr(C)]` struct of NEON vectors;
        // volatile zero-fill prevents dead-store elimination of epoch SHA-256 midstate words.
        unsafe {
            std::ptr::write_volatile(self, std::mem::zeroed());
        }
        std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
    }
}

impl ArmDual8Pre {
    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn new(t: &ArmFast, kp: *const u32) -> Self {
        let mid_a = vld1q_u32(t.mid.as_ptr());
        let mid_e = vld1q_u32(t.mid.as_ptr().add(4));
        let w = &t.head_words[0];
        let b0_m0 = vld1q_u32(w.as_ptr());
        let b0_m1 = vld1q_u32(w.as_ptr().add(4));
        let b0_m2 = vld1q_u32(w.as_ptr().add(8));
        let b0_m3 = vld1q_u32(w.as_ptr().add(12));
        Self {
            mid_a,
            mid_e,
            b0_m0,
            b0_m1,
            b0_m2,
            b0_m3,
            wk1: vaddq_u32(b0_m1, kq(kp, 1)),
            wk2: vaddq_u32(b0_m2, kq(kp, 2)),
            wk3: vaddq_u32(b0_m3, kq(kp, 3)),
            su0_12: vsha256su0q_u32(b0_m1, b0_m2),
            su0_23: vsha256su0q_u32(b0_m2, b0_m3),
        }
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn digest_top_4x(&self, kp: *const u32, outer: &OuterPre, seq_be: [u32; 4]) -> [u32; 4] {
        let (mut a0, mut e0) = (self.mid_a, self.mid_e);
        let (mut a1, mut e1) = (self.mid_a, self.mid_e);
        let (mut a2, mut e2) = (self.mid_a, self.mid_e);
        let (mut a3, mut e3) = (self.mid_a, self.mid_e);

        let mut m00 = vsetq_lane_u32::<2>(seq_be[0], self.b0_m0);
        let mut m10 = vsetq_lane_u32::<2>(seq_be[1], self.b0_m0);
        let mut m20 = vsetq_lane_u32::<2>(seq_be[2], self.b0_m0);
        let mut m30 = vsetq_lane_u32::<2>(seq_be[3], self.b0_m0);

        let k0 = kq(kp, 0);
        round_quad!(a0, e0, vaddq_u32(m00, k0));
        round_quad!(a1, e1, vaddq_u32(m10, k0));
        round_quad!(a2, e2, vaddq_u32(m20, k0));
        round_quad!(a3, e3, vaddq_u32(m30, k0));
        sched_quad!(m00, self.b0_m1, self.b0_m2, self.b0_m3);
        sched_quad!(m10, self.b0_m1, self.b0_m2, self.b0_m3);
        sched_quad!(m20, self.b0_m1, self.b0_m2, self.b0_m3);
        sched_quad!(m30, self.b0_m1, self.b0_m2, self.b0_m3);

        round_quad!(a0, e0, self.wk1);
        round_quad!(a1, e1, self.wk1);
        round_quad!(a2, e2, self.wk1);
        round_quad!(a3, e3, self.wk1);
        let mut m01 = vsha256su1q_u32(self.su0_12, self.b0_m3, m00);
        let mut m11 = vsha256su1q_u32(self.su0_12, self.b0_m3, m10);
        let mut m21 = vsha256su1q_u32(self.su0_12, self.b0_m3, m20);
        let mut m31 = vsha256su1q_u32(self.su0_12, self.b0_m3, m30);

        round_quad!(a0, e0, self.wk2);
        round_quad!(a1, e1, self.wk2);
        round_quad!(a2, e2, self.wk2);
        round_quad!(a3, e3, self.wk2);
        let mut m02 = vsha256su1q_u32(self.su0_23, m00, m01);
        let mut m12 = vsha256su1q_u32(self.su0_23, m10, m11);
        let mut m22 = vsha256su1q_u32(self.su0_23, m20, m21);
        let mut m32 = vsha256su1q_u32(self.su0_23, m30, m31);

        round_quad!(a0, e0, self.wk3);
        round_quad!(a1, e1, self.wk3);
        round_quad!(a2, e2, self.wk3);
        round_quad!(a3, e3, self.wk3);
        let mut m03 = vsha256su1q_u32(vsha256su0q_u32(self.b0_m3, m00), m01, m02);
        let mut m13 = vsha256su1q_u32(vsha256su0q_u32(self.b0_m3, m10), m11, m12);
        let mut m23 = vsha256su1q_u32(vsha256su0q_u32(self.b0_m3, m20), m21, m22);
        let mut m33 = vsha256su1q_u32(vsha256su0q_u32(self.b0_m3, m30), m31, m32);

        tail_quads_4x!(
            kp, a0, e0, m00, m01, m02, m03, a1, e1, m10, m11, m12, m13, a2, e2, m20, m21, m22, m23,
            a3, e3, m30, m31, m32, m33
        );
        outer.hash_top_4x(
            kp,
            vaddq_u32(a0, self.mid_a),
            vaddq_u32(e0, self.mid_e),
            vaddq_u32(a1, self.mid_a),
            vaddq_u32(e1, self.mid_e),
            vaddq_u32(a2, self.mid_a),
            vaddq_u32(e2, self.mid_e),
            vaddq_u32(a3, self.mid_a),
            vaddq_u32(e3, self.mid_e),
        )
    }
}

/// 4-lane Dual-52 (`slot == 44, slot_len == 4, head_len == 1, kw.is_empty()`) NEON state:
/// single-op `vsetq_lane_u32::<3>` splice, folded `m4` (zero `su0/su1`), folded `m5` (zero `su0`),
/// precomputed `wk3`, and 28/32 register-resident 4-lane execution.
#[repr(C)]
struct ArmDual52Pre {
    mid_a: uint32x4_t,
    mid_e: uint32x4_t,
    pre_a: uint32x4_t,
    pre_e: uint32x4_t,
    b0_m2: uint32x4_t,
    b0_m3: uint32x4_t,
    wk3: uint32x4_t,
    c_m4: uint32x4_t,
    c18: u32,
    su0_12: uint32x4_t,
}

impl Drop for ArmDual52Pre {
    fn drop(&mut self) {
        // SAFETY: `ArmDual52Pre` is a plain-old-data `#[repr(C)]` struct of NEON vectors and `u32`;
        // volatile zero-fill prevents dead-store elimination of epoch SHA-256 midstate words.
        unsafe {
            std::ptr::write_volatile(self, std::mem::zeroed());
        }
        std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
    }
}

impl ArmDual52Pre {
    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn new(t: &ArmFast, kp: *const u32) -> Self {
        let mid_a = vld1q_u32(t.mid.as_ptr());
        let mid_e = vld1q_u32(t.mid.as_ptr().add(4));
        let w = &t.head_words[0];
        let b0_0 = vld1q_u32(w.as_ptr());
        let b0_1 = vld1q_u32(w.as_ptr().add(4));
        let b0_m2 = vld1q_u32(w.as_ptr().add(8));
        let b0_m3 = vld1q_u32(w.as_ptr().add(12));
        let mut pre_a = mid_a;
        let mut pre_e = mid_e;
        round_quad!(pre_a, pre_e, vaddq_u32(b0_0, kq(kp, 0)));
        round_quad!(pre_a, pre_e, vaddq_u32(b0_1, kq(kp, 1)));
        let wk3 = vaddq_u32(b0_m3, kq(kp, 3));
        let w16 = w[0]
            .wrapping_add(ssig0(w[1]))
            .wrapping_add(w[9])
            .wrapping_add(ssig1(w[14]));
        let w17 = w[1]
            .wrapping_add(ssig0(w[2]))
            .wrapping_add(w[10])
            .wrapping_add(ssig1(w[15]));
        let c18 = w[2].wrapping_add(ssig0(w[3])).wrapping_add(ssig1(w16));
        let w19 = w[3]
            .wrapping_add(ssig0(w[4]))
            .wrapping_add(w[12])
            .wrapping_add(ssig1(w17));
        let m4_arr = [w16, w17, c18, w19];
        let c_m4 = vld1q_u32(m4_arr.as_ptr());
        // SHA256SU0(b0_1, b0_m2) reads only w8 from b0_m2 (independent of w11).
        let su0_12 = vsha256su0q_u32(b0_1, b0_m2);
        Self {
            mid_a,
            mid_e,
            pre_a,
            pre_e,
            b0_m2,
            b0_m3,
            wk3,
            c_m4,
            c18,
            su0_12,
        }
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn digest_top_4x(&self, kp: *const u32, outer: &OuterPre, lts_be: [u32; 4]) -> [u32; 4] {
        let (mut a0, mut e0) = (self.pre_a, self.pre_e);
        let (mut a1, mut e1) = (self.pre_a, self.pre_e);
        let (mut a2, mut e2) = (self.pre_a, self.pre_e);
        let (mut a3, mut e3) = (self.pre_a, self.pre_e);

        // Single-op INS replaces 2x vqtbl2q_u8 + 2x vorrq_u32.
        let mut m02 = vsetq_lane_u32::<3>(lts_be[0], self.b0_m2);
        let mut m12 = vsetq_lane_u32::<3>(lts_be[1], self.b0_m2);
        let mut m22 = vsetq_lane_u32::<3>(lts_be[2], self.b0_m2);
        let mut m32 = vsetq_lane_u32::<3>(lts_be[3], self.b0_m2);
        let mut m03 = self.b0_m3;
        let mut m13 = self.b0_m3;
        let mut m23 = self.b0_m3;
        let mut m33 = self.b0_m3;

        // Folded m4 (zero su0/su1) and folded m5 (zero su0).
        let mut m00 = vsetq_lane_u32::<2>(self.c18.wrapping_add(lts_be[0]), self.c_m4);
        let mut m10 = vsetq_lane_u32::<2>(self.c18.wrapping_add(lts_be[1]), self.c_m4);
        let mut m20 = vsetq_lane_u32::<2>(self.c18.wrapping_add(lts_be[2]), self.c_m4);
        let mut m30 = vsetq_lane_u32::<2>(self.c18.wrapping_add(lts_be[3]), self.c_m4);
        let mut m01 = vsha256su1q_u32(self.su0_12, self.b0_m3, m00);
        let mut m11 = vsha256su1q_u32(self.su0_12, self.b0_m3, m10);
        let mut m21 = vsha256su1q_u32(self.su0_12, self.b0_m3, m20);
        let mut m31 = vsha256su1q_u32(self.su0_12, self.b0_m3, m30);

        // Quad 2 (rounds 8..11) + m6.
        let k2 = kq(kp, 2);
        round_quad!(a0, e0, vaddq_u32(m02, k2));
        round_quad!(a1, e1, vaddq_u32(m12, k2));
        round_quad!(a2, e2, vaddq_u32(m22, k2));
        round_quad!(a3, e3, vaddq_u32(m32, k2));
        sched_quad!(m02, m03, m00, m01);
        sched_quad!(m12, m13, m10, m11);
        sched_quad!(m22, m23, m20, m21);
        sched_quad!(m32, m33, m30, m31);

        // Quad 3 (rounds 12..15, precomputed wk3) + m7.
        round_quad!(a0, e0, self.wk3);
        round_quad!(a1, e1, self.wk3);
        round_quad!(a2, e2, self.wk3);
        round_quad!(a3, e3, self.wk3);
        sched_quad!(m03, m00, m01, m02);
        sched_quad!(m13, m10, m11, m12);
        sched_quad!(m23, m20, m21, m22);
        sched_quad!(m33, m30, m31, m32);

        tail_quads_4x!(
            kp, a0, e0, m00, m01, m02, m03, a1, e1, m10, m11, m12, m13, a2, e2, m20, m21, m22, m23,
            a3, e3, m30, m31, m32, m33
        );
        outer.hash_top_4x(
            kp,
            vaddq_u32(a0, self.mid_a),
            vaddq_u32(e0, self.mid_e),
            vaddq_u32(a1, self.mid_a),
            vaddq_u32(e1, self.mid_e),
            vaddq_u32(a2, self.mid_a),
            vaddq_u32(e2, self.mid_e),
            vaddq_u32(a3, self.mid_a),
            vaddq_u32(e3, self.mid_e),
        )
    }
}

/// Build the 6 `vqtbl2q_u8` shuffle masks mapping `(v0, v1)` (big-endian `u32` words) directly
/// into the 6 `uint32x4_t` vectors `[b0[0..4], b1[0..2]]` at arbitrary byte offset `slot` (`0..64`),
/// with `0xFF` outside the slot so `vqtbl2q_u8` writes zeros there.
fn slot_tbl_masks(slot: usize, slot_len: usize) -> [[u8; 16]; 6] {
    let mut masks = [[0xFFu8; 16]; 6];
    for (k, mask) in masks.iter_mut().enumerate() {
        for (j, byte) in mask.iter_mut().enumerate() {
            let p = 16 * k + (j ^ 3);
            if p >= slot && p < slot + slot_len {
                #[allow(clippy::cast_possible_truncation, reason = "p - slot is in 0..32")]
                {
                    *byte = ((p - slot) ^ 3) as u8;
                }
            }
        }
    }
    masks
}

/// Chunk-scoped NEON state for an [`ArmFast`] template.
struct TplPre<'a> {
    mid_a: uint32x4_t,
    mid_e: uint32x4_t,
    pre_a: uint32x4_t,
    pre_e: uint32x4_t,
    skip_quads: usize,
    head_len: usize,
    b0: [uint32x4_t; 4],
    b1: [uint32x4_t; 4],
    /// Branchless `vqtbl2q_u8` masks for `b0[skip_quads..4]` and `b1[0..2]`.
    tbl: [uint8x16_t; 6],
    su0_01: uint32x4_t,
    su0_12: uint32x4_t,
    b1_wk2: uint32x4_t,
    b1_wk3: uint32x4_t,
    b1_su0_23: uint32x4_t,
    kw: &'a [Kw],
}

impl<'a> TplPre<'a> {
    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn new(t: &'a ArmFast, kp: *const u32) -> Self {
        let mid_a = vld1q_u32(t.mid.as_ptr());
        let mid_e = vld1q_u32(t.mid.as_ptr().add(4));
        let b0 = [
            vld1q_u32(t.head_words[0].as_ptr()),
            vld1q_u32(t.head_words[0].as_ptr().add(4)),
            vld1q_u32(t.head_words[0].as_ptr().add(8)),
            vld1q_u32(t.head_words[0].as_ptr().add(12)),
        ];
        let b1 = [
            vld1q_u32(t.head_words[1].as_ptr()),
            vld1q_u32(t.head_words[1].as_ptr().add(4)),
            vld1q_u32(t.head_words[1].as_ptr().add(8)),
            vld1q_u32(t.head_words[1].as_ptr().add(12)),
        ];
        let skip_quads = t.slot / 16;
        let mut pre_a = mid_a;
        let mut pre_e = mid_e;
        if skip_quads >= 1 {
            round_quad!(pre_a, pre_e, vaddq_u32(b0[0], kq(kp, 0)));
        }
        if skip_quads >= 2 {
            round_quad!(pre_a, pre_e, vaddq_u32(b0[1], kq(kp, 1)));
        }
        if skip_quads >= 3 {
            round_quad!(pre_a, pre_e, vaddq_u32(b0[2], kq(kp, 2)));
        }
        let masks = slot_tbl_masks(t.slot, t.slot_len);
        let tbl = [
            vld1q_u8(masks[0].as_ptr()),
            vld1q_u8(masks[1].as_ptr()),
            vld1q_u8(masks[2].as_ptr()),
            vld1q_u8(masks[3].as_ptr()),
            vld1q_u8(masks[4].as_ptr()),
            vld1q_u8(masks[5].as_ptr()),
        ];
        let su0_01 = vsha256su0q_u32(b0[0], b0[1]);
        let su0_12 = vsha256su0q_u32(b0[1], b0[2]);
        let b1_wk2 = vaddq_u32(b1[2], kq(kp, 2));
        let b1_wk3 = vaddq_u32(b1[3], kq(kp, 3));
        let b1_su0_23 = vsha256su0q_u32(b1[2], b1[3]);
        Self {
            mid_a,
            mid_e,
            pre_a,
            pre_e,
            skip_quads,
            head_len: t.head_len,
            b0,
            b1,
            tbl,
            su0_01,
            su0_12,
            b1_wk2,
            b1_wk3,
            b1_su0_23,
            kw: &t.kw,
        }
    }

    /// Branchless `vqtbl2q_u8` splice of `(v0, v1)` into `b0[0..4]` and `b1[0..2]`.
    /// Only touches the vectors the slot can reach (`skip_quads..` in `b0`, and `b1[0..2]` if `head_len == 2`).
    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn splice_b0(&self, v0: uint32x4_t, v1: uint32x4_t) -> [uint32x4_t; 4] {
        let pair = uint8x16x2_t(vreinterpretq_u8_u32(v0), vreinterpretq_u8_u32(v1));
        let mut m = self.b0;
        if self.skip_quads == 0 {
            m[0] = vorrq_u32(m[0], vreinterpretq_u32_u8(vqtbl2q_u8(pair, self.tbl[0])));
        }
        if self.skip_quads <= 1 {
            m[1] = vorrq_u32(m[1], vreinterpretq_u32_u8(vqtbl2q_u8(pair, self.tbl[1])));
        }
        if self.skip_quads <= 2 {
            m[2] = vorrq_u32(m[2], vreinterpretq_u32_u8(vqtbl2q_u8(pair, self.tbl[2])));
        }
        m[3] = vorrq_u32(m[3], vreinterpretq_u32_u8(vqtbl2q_u8(pair, self.tbl[3])));
        m
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn splice_b1(&self, v0: uint32x4_t, v1: uint32x4_t) -> [uint32x4_t; 2] {
        let pair = uint8x16x2_t(vreinterpretq_u8_u32(v0), vreinterpretq_u8_u32(v1));
        [
            vorrq_u32(
                self.b1[0],
                vreinterpretq_u32_u8(vqtbl2q_u8(pair, self.tbl[4])),
            ),
            vorrq_u32(
                self.b1[1],
                vreinterpretq_u32_u8(vqtbl2q_u8(pair, self.tbl[5])),
            ),
        ]
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn b0_2x(
        &self,
        kp: *const u32,
        b0: [uint32x4_t; 4],
        b1: [uint32x4_t; 4],
    ) -> [(uint32x4_t, uint32x4_t); 2] {
        let [mut m00, mut m01, mut m02, mut m03] = b0;
        let [mut m10, mut m11, mut m12, mut m13] = b1;
        let (mut a0, mut e0) = (self.pre_a, self.pre_e);
        let (mut a1, mut e1) = (self.pre_a, self.pre_e);
        match self.skip_quads {
            0 => {
                let k0 = kq(kp, 0);
                round_quad!(a0, e0, vaddq_u32(m00, k0));
                round_quad!(a1, e1, vaddq_u32(m10, k0));
                sched_quad!(m00, m01, m02, m03);
                sched_quad!(m10, m11, m12, m13);
                let k1 = kq(kp, 1);
                round_quad!(a0, e0, vaddq_u32(m01, k1));
                round_quad!(a1, e1, vaddq_u32(m11, k1));
                sched_quad!(m01, m02, m03, m00);
                sched_quad!(m11, m12, m13, m10);
                let k2 = kq(kp, 2);
                round_quad!(a0, e0, vaddq_u32(m02, k2));
                round_quad!(a1, e1, vaddq_u32(m12, k2));
                sched_quad!(m02, m03, m00, m01);
                sched_quad!(m12, m13, m10, m11);
            }
            1 => {
                sched_quad!(m00, m01, m02, m03);
                sched_quad!(m10, m11, m12, m13);
                let k1 = kq(kp, 1);
                round_quad!(a0, e0, vaddq_u32(m01, k1));
                round_quad!(a1, e1, vaddq_u32(m11, k1));
                sched_quad!(m01, m02, m03, m00);
                sched_quad!(m11, m12, m13, m10);
                let k2 = kq(kp, 2);
                round_quad!(a0, e0, vaddq_u32(m02, k2));
                round_quad!(a1, e1, vaddq_u32(m12, k2));
                sched_quad!(m02, m03, m00, m01);
                sched_quad!(m12, m13, m10, m11);
            }
            2 => {
                m00 = vsha256su1q_u32(self.su0_01, m02, m03);
                m10 = vsha256su1q_u32(self.su0_01, m12, m13);
                sched_quad!(m01, m02, m03, m00);
                sched_quad!(m11, m12, m13, m10);
                let k2 = kq(kp, 2);
                round_quad!(a0, e0, vaddq_u32(m02, k2));
                round_quad!(a1, e1, vaddq_u32(m12, k2));
                sched_quad!(m02, m03, m00, m01);
                sched_quad!(m12, m13, m10, m11);
            }
            _ => {
                m00 = vsha256su1q_u32(self.su0_01, m02, m03);
                m10 = vsha256su1q_u32(self.su0_01, m12, m13);
                m01 = vsha256su1q_u32(self.su0_12, m03, m00);
                m11 = vsha256su1q_u32(self.su0_12, m13, m10);
                sched_quad!(m02, m03, m00, m01);
                sched_quad!(m12, m13, m10, m11);
            }
        }
        let k3 = kq(kp, 3);
        round_quad!(a0, e0, vaddq_u32(m03, k3));
        round_quad!(a1, e1, vaddq_u32(m13, k3));
        sched_quad!(m03, m00, m01, m02);
        sched_quad!(m13, m10, m11, m12);
        tail_quads_2x!(kp, a0, e0, m00, m01, m02, m03, a1, e1, m10, m11, m12, m13);
        [
            (vaddq_u32(a0, self.mid_a), vaddq_u32(e0, self.mid_e)),
            (vaddq_u32(a1, self.mid_a), vaddq_u32(e1, self.mid_e)),
        ]
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn b1_2x(
        &self,
        kp: *const u32,
        st: [(uint32x4_t, uint32x4_t); 2],
        v0: [uint32x4_t; 2],
        v1: [uint32x4_t; 2],
    ) -> [(uint32x4_t, uint32x4_t); 2] {
        let [(a0_0, e0_0), (a1_0, e1_0)] = st;
        let (mut a0, mut e0) = (a0_0, e0_0);
        let (mut a1, mut e1) = (a1_0, e1_0);
        let [mut m00, mut m01] = v0;
        let [mut m10, mut m11] = v1;
        let c2 = self.b1[2];
        let c3 = self.b1[3];
        let k0 = kq(kp, 0);
        round_quad!(a0, e0, vaddq_u32(m00, k0));
        round_quad!(a1, e1, vaddq_u32(m10, k0));
        sched_quad!(m00, m01, c2, c3);
        sched_quad!(m10, m11, c2, c3);
        let k1 = kq(kp, 1);
        round_quad!(a0, e0, vaddq_u32(m01, k1));
        round_quad!(a1, e1, vaddq_u32(m11, k1));
        sched_quad!(m01, c2, c3, m00);
        sched_quad!(m11, c2, c3, m10);
        round_quad!(a0, e0, self.b1_wk2);
        round_quad!(a1, e1, self.b1_wk2);
        let mut m02 = vsha256su1q_u32(self.b1_su0_23, m00, m01);
        let mut m12 = vsha256su1q_u32(self.b1_su0_23, m10, m11);
        round_quad!(a0, e0, self.b1_wk3);
        round_quad!(a1, e1, self.b1_wk3);
        let mut m03 = vsha256su1q_u32(vsha256su0q_u32(c3, m00), m01, m02);
        let mut m13 = vsha256su1q_u32(vsha256su0q_u32(c3, m10), m11, m12);
        tail_quads_2x!(kp, a0, e0, m00, m01, m02, m03, a1, e1, m10, m11, m12, m13);
        [
            (vaddq_u32(a0, a0_0), vaddq_u32(e0, e0_0)),
            (vaddq_u32(a1, a1_0), vaddq_u32(e1, e1_0)),
        ]
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn digest_2x(
        &self,
        kp: *const u32,
        outer: &OuterPre,
        vals: [(uint32x4_t, uint32x4_t); 2],
    ) -> [(uint32x4_t, uint32x4_t); 2] {
        let b0_0 = self.splice_b0(vals[0].0, vals[0].1);
        let b0_1 = self.splice_b0(vals[1].0, vals[1].1);
        let mut st = self.b0_2x(kp, b0_0, b0_1);
        if self.head_len == 2 {
            let b1_0 = self.splice_b1(vals[0].0, vals[0].1);
            let b1_1 = self.splice_b1(vals[1].0, vals[1].1);
            st = self.b1_2x(kp, st, b1_0, b1_1);
        }
        for kw in self.kw {
            st = compress_kw_2x(st, kw);
        }
        outer.hash_2x(kp, st[0].0, st[0].1, st[1].0, st[1].1)
    }
}

#[inline]
#[target_feature(enable = "neon,sha2")]
unsafe fn compress_kw_1x(st: (uint32x4_t, uint32x4_t), kw: &Kw) -> (uint32x4_t, uint32x4_t) {
    let (mut a, mut e) = st;
    let p = kw.as_ptr();
    macro_rules! kw_step {
        ($q:expr) => {{
            let wk = vld1q_u32(p.add(4 * $q));
            round_quad!(a, e, wk);
        }};
    }
    kw_step!(0);
    kw_step!(1);
    kw_step!(2);
    kw_step!(3);
    kw_step!(4);
    kw_step!(5);
    kw_step!(6);
    kw_step!(7);
    kw_step!(8);
    kw_step!(9);
    kw_step!(10);
    kw_step!(11);
    kw_step!(12);
    kw_step!(13);
    kw_step!(14);
    kw_step!(15);
    (vaddq_u32(a, st.0), vaddq_u32(e, st.1))
}

#[inline]
#[target_feature(enable = "neon,sha2")]
unsafe fn compress_kw_2x(
    st: [(uint32x4_t, uint32x4_t); 2],
    kw: &Kw,
) -> [(uint32x4_t, uint32x4_t); 2] {
    let [(a0_0, e0_0), (a1_0, e1_0)] = st;
    let (mut a0, mut e0) = (a0_0, e0_0);
    let (mut a1, mut e1) = (a1_0, e1_0);
    let p = kw.as_ptr();
    macro_rules! kw_step {
        ($q:expr) => {{
            let wk = vld1q_u32(p.add(4 * $q));
            round_quad!(a0, e0, wk);
            round_quad!(a1, e1, wk);
        }};
    }
    kw_step!(0);
    kw_step!(1);
    kw_step!(2);
    kw_step!(3);
    kw_step!(4);
    kw_step!(5);
    kw_step!(6);
    kw_step!(7);
    kw_step!(8);
    kw_step!(9);
    kw_step!(10);
    kw_step!(11);
    kw_step!(12);
    kw_step!(13);
    kw_step!(14);
    kw_step!(15);
    [
        (vaddq_u32(a0, a0_0), vaddq_u32(e0, e0_0)),
        (vaddq_u32(a1, a1_0), vaddq_u32(e1, e1_0)),
    ]
}

/// Unrolled 1-lane compression of a 64-byte block (zero spills, inlined into subset runner).
#[inline]
#[target_feature(enable = "neon,sha2")]
unsafe fn compress_block_1x(
    kp: *const u32,
    st: (uint32x4_t, uint32x4_t),
    block: &[u8; 64],
) -> (uint32x4_t, uint32x4_t) {
    let p = block.as_ptr();
    let mut m0 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p)));
    let mut m1 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p.add(16))));
    let mut m2 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p.add(32))));
    let mut m3 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p.add(48))));
    let (mut a, mut e) = st;
    macro_rules! step_s {
        ($q:expr, $u:expr, $v:expr, $x:expr, $y:expr) => {{
            round_quad!(a, e, vaddq_u32($u, kq(kp, $q)));
            sched_quad!($u, $v, $x, $y);
        }};
    }
    macro_rules! step_o {
        ($q:expr, $u:expr) => {{
            round_quad!(a, e, vaddq_u32($u, kq(kp, $q)));
        }};
    }
    step_s!(0, m0, m1, m2, m3);
    step_s!(1, m1, m2, m3, m0);
    step_s!(2, m2, m3, m0, m1);
    step_s!(3, m3, m0, m1, m2);
    step_s!(4, m0, m1, m2, m3);
    step_s!(5, m1, m2, m3, m0);
    step_s!(6, m2, m3, m0, m1);
    step_s!(7, m3, m0, m1, m2);
    step_s!(8, m0, m1, m2, m3);
    step_s!(9, m1, m2, m3, m0);
    step_s!(10, m2, m3, m0, m1);
    step_s!(11, m3, m0, m1, m2);
    step_o!(12, m0);
    step_o!(13, m1);
    step_o!(14, m2);
    step_o!(15, m3);
    (vaddq_u32(a, st.0), vaddq_u32(e, st.1))
}

/// Unrolled 2-lane compression of two 64-byte blocks (zero spills).
#[inline]
#[target_feature(enable = "neon,sha2")]
unsafe fn compress_blocks_2x(
    kp: *const u32,
    st: [(uint32x4_t, uint32x4_t); 2],
    b0: &[u8; 64],
    b1: &[u8; 64],
) -> [(uint32x4_t, uint32x4_t); 2] {
    let [(a0_0, e0_0), (a1_0, e1_0)] = st;
    let p0 = b0.as_ptr();
    let p1 = b1.as_ptr();
    let mut m00 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p0)));
    let mut m01 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p0.add(16))));
    let mut m02 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p0.add(32))));
    let mut m03 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p0.add(48))));
    let mut m10 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p1)));
    let mut m11 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p1.add(16))));
    let mut m12 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p1.add(32))));
    let mut m13 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p1.add(48))));
    let (mut a0, mut e0) = (a0_0, e0_0);
    let (mut a1, mut e1) = (a1_0, e1_0);
    let k0 = kq(kp, 0);
    round_quad!(a0, e0, vaddq_u32(m00, k0));
    round_quad!(a1, e1, vaddq_u32(m10, k0));
    sched_quad!(m00, m01, m02, m03);
    sched_quad!(m10, m11, m12, m13);
    let k1 = kq(kp, 1);
    round_quad!(a0, e0, vaddq_u32(m01, k1));
    round_quad!(a1, e1, vaddq_u32(m11, k1));
    sched_quad!(m01, m02, m03, m00);
    sched_quad!(m11, m12, m13, m10);
    let k2 = kq(kp, 2);
    round_quad!(a0, e0, vaddq_u32(m02, k2));
    round_quad!(a1, e1, vaddq_u32(m12, k2));
    sched_quad!(m02, m03, m00, m01);
    sched_quad!(m12, m13, m10, m11);
    let k3 = kq(kp, 3);
    round_quad!(a0, e0, vaddq_u32(m03, k3));
    round_quad!(a1, e1, vaddq_u32(m13, k3));
    sched_quad!(m03, m00, m01, m02);
    sched_quad!(m13, m10, m11, m12);
    tail_quads_2x!(kp, a0, e0, m00, m01, m02, m03, a1, e1, m10, m11, m12, m13);
    [
        (vaddq_u32(a0, a0_0), vaddq_u32(e0, e0_0)),
        (vaddq_u32(a1, a1_0), vaddq_u32(e1, e1_0)),
    ]
}

/// 32 bytes as the two vectors of big-endian words a template's slot takes.
#[inline]
#[target_feature(enable = "neon,sha2")]
unsafe fn value_q(v: &[u8; 32]) -> (uint32x4_t, uint32x4_t) {
    (
        vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(v.as_ptr()))),
        vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(v.as_ptr().add(16)))),
    )
}

/// Mode 1 (pins nonce) or mode 4 (its AES nonce, `aes`) on ARMv8 SHA-2.
pub(crate) unsafe fn pins(
    plan: &crate::fast::Plan,
    job: &Job,
    p: &PinsNonce,
    aes: Option<&crate::fast::Aes>,
    outputs: &ArmFast,
    d1: &ArmFast,
    d0: &ArmFast,
    digests: &[Fast],
    first_filter: &Filter,
    i0: usize,
    a: u64,
    b: u64,
    out: &mut Vec<Hit>,
) {
    pins_2x(
        plan,
        job,
        p,
        aes,
        outputs,
        d1,
        d0,
        digests,
        first_filter,
        i0,
        a,
        b,
        out,
    );
}

#[cold]
#[inline(never)]
#[target_feature(enable = "neon,sha2")]
unsafe fn check_pins_cold(
    plan: &crate::fast::Plan,
    job: &Job,
    p: &PinsNonce,
    digests: &[Fast],
    i0: usize,
    k: u64,
    outs: (uint32x4_t, uint32x4_t),
    z1: (uint32x4_t, uint32x4_t),
    z0: (uint32x4_t, uint32x4_t),
    out: &mut Vec<Hit>,
) {
    let z0b = state_to_bytes(z0.0, z0.1);
    let z1b = state_to_bytes(z1.0, z1.1);
    let outsb = state_to_bytes(outs.0, outs.1);
    if let Some(kid) = plan.pins_cold(job, p, digests, &outsb, (i0, z1b, z0b)) {
        out.push(Hit { index: k, kid });
    }
}

#[target_feature(enable = "neon,sha2")]
unsafe fn pins_2x(
    plan: &crate::fast::Plan,
    job: &Job,
    p: &PinsNonce,
    aes: Option<&crate::fast::Aes>,
    outputs: &ArmFast,
    d1: &ArmFast,
    d0: &ArmFast,
    digests: &[Fast],
    first_filter: &Filter,
    i0: usize,
    a: u64,
    b: u64,
    out: &mut Vec<Hit>,
) {
    let kp = K256.as_ptr();
    let outer = OuterPre::new(kp);
    let op = TplPre::new(outputs, kp);
    let d1p = TplPre::new(d1, kp);
    let d0p = TplPre::new(d0, kp);
    let m3 = vsetq_lane_u32::<3>(320, vdupq_n_u32(0));
    let wk3 = vaddq_u32(m3, kq(kp, 3));
    let mut np = NoncePreMem::zeroed();
    NoncePreMem::build(&p.seed, kp, &mut np);
    let mut k = a;
    while k < b {
        let k0 = k;
        let k1 = k.saturating_add(1);
        let nonces = match aes {
            None => np.nonces_2x(kp, outer.iv_a, outer.iv_e, m3, wk3, k0, k1),
            Some(aes) => {
                let mut n = match &aes.arm {
                    Some(arm) => crate::aes::arm::Keys::nonces_2x(arm, [k0, k1]),
                    None => [aes.keys.nonce(k0), aes.keys.nonce(k1)],
                };
                let q = [value_q(&n[0]), value_q(&n[1])];
                zeroize::Zeroize::zeroize(&mut n);
                q
            }
        };
        let outs = op.digest_2x(kp, &outer, nonces);
        let z1 = d1p.digest_2x(kp, &outer, outs);
        let z0 = d0p.digest_2x(kp, &outer, outs);
        if first_filter.pass_top32(vgetq_lane_u32::<0>(z0[0].0), vgetq_lane_u32::<0>(z1[0].0)) {
            check_pins_cold(plan, job, p, digests, i0, k0, outs[0], z1[0], z0[0], out);
        }
        if k1 < b
            && k1 != k0
            && first_filter.pass_top32(vgetq_lane_u32::<0>(z0[1].0), vgetq_lane_u32::<0>(z1[1].0))
        {
            check_pins_cold(plan, job, p, digests, i0, k1, outs[1], z1[1], z0[1], out);
        }
        k = k.saturating_add(2);
    }
}

struct EpochColdCtx<'a> {
    plan: &'a crate::fast::Plan,
    job: &'a Job,
    e: &'a PinsEpoch,
    digests: &'a [EpochFast],
    stage2: Option<&'a Stage2>,
    i0: usize,
    z0_idx: usize,
    rad0: u32,
    sec_gate: Option<(usize, u32)>,
}

#[cold]
#[inline(never)]
#[target_feature(enable = "neon,sha2")]
unsafe fn check_epoch_dual52_cold(
    ctx: &EpochColdCtx<'_>,
    k: u64,
    z1_top: u32,
    z0_top: u32,
    out: &mut Vec<Hit>,
) {
    let lt = (u32::try_from(k).unwrap_or(u32::MAX) ^ ctx.e.mask).to_le_bytes();
    if let Some(s2) = ctx.stage2 {
        if !s2.pass(ctx.rad0, z0_top, z1_top) {
            return;
        }
        if let Some((i1, rad1)) = ctx.sec_gate {
            if let Some(d_sec) = ctx.digests.get(i1) {
                if !s2.pass(rad1, z0_top, d_sec.digest_top32(lt)) {
                    return;
                }
            }
        }
    }
    let (Some(d1), Some(d0)) = (ctx.digests.get(ctx.i0), ctx.digests.get(ctx.z0_idx)) else {
        return;
    };
    let z1b = d1.digest(lt);
    let z0b = d0.digest(lt);
    if let Some(kid) = ctx
        .plan
        .epoch_cold(ctx.job, ctx.e, ctx.digests, lt, (ctx.i0, z1b, z0b))
    {
        out.push(Hit { index: k, kid });
    }
}

#[cold]
#[inline(never)]
#[target_feature(enable = "neon,sha2")]
unsafe fn check_epoch_cold(
    ctx: &EpochColdCtx<'_>,
    k: u64,
    lt: [u8; 4],
    z1: (uint32x4_t, uint32x4_t),
    z0: (uint32x4_t, uint32x4_t),
    out: &mut Vec<Hit>,
) {
    if let Some(s2) = ctx.stage2 {
        let z0_top = vgetq_lane_u32::<0>(z0.0);
        let z1_top = vgetq_lane_u32::<0>(z1.0);
        if !s2.pass(ctx.rad0, z0_top, z1_top) {
            return;
        }
        if let Some((i1, rad1)) = ctx.sec_gate {
            if let Some(d_sec) = ctx.digests.get(i1) {
                if !s2.pass(rad1, z0_top, d_sec.digest_top32(lt)) {
                    return;
                }
            }
        }
    }
    let z0b = state_to_bytes(z0.0, z0.1);
    let z1b = state_to_bytes(z1.0, z1.1);
    if let Some(kid) = ctx
        .plan
        .epoch_cold(ctx.job, ctx.e, ctx.digests, lt, (ctx.i0, z1b, z0b))
    {
        out.push(Hit { index: k, kid });
    }
}

/// Mode 5 (a `two-level` epoch) on ARMv8 SHA-2: dispatches to 4-lane Dual-52 NEON (`28/32` regs)
/// when both descriptors have `slot == 44 && nb == 1`, else 2-lane generic `epoch_2x`.
pub(crate) unsafe fn epoch(
    plan: &crate::fast::Plan,
    job: &Job,
    e: &PinsEpoch,
    d1: &ArmFast,
    d0: &ArmFast,
    digests: &[EpochFast],
    first_filter: &Filter,
    stage2: Option<&Stage2>,
    i0: usize,
    a: u64,
    b: u64,
    out: &mut Vec<Hit>,
) {
    let z0_idx = match e.topology {
        Topology::Chain => i0 + 1,
        Topology::Star => e.order.len(),
    };
    let rad0 = job.windows.get(i0).map_or(u32::MAX, Stage2::rad_of);
    let sec_gate = (e.topology == Topology::Star)
        .then(|| {
            let i1 = *e.order.get(1)? as usize;
            let rad1 = Stage2::rad_of(job.windows.get(i1)?);
            Some((i1, rad1))
        })
        .flatten();
    let ctx = EpochColdCtx {
        plan,
        job,
        e,
        digests,
        stage2,
        i0,
        z0_idx,
        rad0,
        sec_gate,
    };
    if d1.is_dual52() && d0.is_dual52() {
        epoch_dual52_4x(&ctx, d1, d0, first_filter, a, b, out);
    } else {
        epoch_2x(&ctx, d1, d0, first_filter, a, b, out);
    }
}

#[inline(never)]
#[target_feature(enable = "neon,sha2")]
unsafe fn epoch_dual52_4x(
    ctx: &EpochColdCtx<'_>,
    d1: &ArmFast,
    d0: &ArmFast,
    first_filter: &Filter,
    a: u64,
    b: u64,
    out: &mut Vec<Hit>,
) {
    let kp = K256.as_ptr();
    let outer = OuterPre::new(kp);
    let d1p = ArmDual52Pre::new(d1, kp);
    let d0p = ArmDual52Pre::new(d0, kp);
    let mask = ctx.e.mask;
    let b = b.min(crate::spend::EPOCH_TRIES);
    let mut k = a;
    while k < b {
        let ks = [0u64, 1, 2, 3].map(|l| k.saturating_add(l));
        let lt_words = ks.map(|j| (u32::try_from(j).unwrap_or(u32::MAX) ^ mask).swap_bytes());
        let z1 = d1p.digest_top_4x(kp, &outer, lt_words);
        let z0 = d0p.digest_top_4x(kp, &outer, lt_words);
        for l in 0..4usize {
            if ks[l] >= b {
                break;
            }
            if first_filter.pass_top32(z0[l], z1[l]) {
                check_epoch_dual52_cold(ctx, ks[l], z1[l], z0[l], out);
            }
        }
        k = k.saturating_add(4);
    }
}

#[inline(never)]
#[target_feature(enable = "neon,sha2")]
unsafe fn epoch_2x(
    ctx: &EpochColdCtx<'_>,
    d1: &ArmFast,
    d0: &ArmFast,
    first_filter: &Filter,
    a: u64,
    b: u64,
    out: &mut Vec<Hit>,
) {
    let kp = K256.as_ptr();
    let outer = OuterPre::new(kp);
    let d1p = TplPre::new(d1, kp);
    let d0p = TplPre::new(d0, kp);
    let mask = ctx.e.mask;
    let b = b.min(crate::spend::EPOCH_TRIES);
    let zero = vdupq_n_u32(0);
    let mut k = a;
    while k < b {
        let k0 = k;
        let k1 = k.saturating_add(1);
        let lt0 = (u32::try_from(k0).unwrap_or(u32::MAX) ^ mask).to_le_bytes();
        let lt1 = (u32::try_from(k1).unwrap_or(u32::MAX) ^ mask).to_le_bytes();
        let vals = [
            (vsetq_lane_u32::<0>(u32::from_be_bytes(lt0), zero), zero),
            (vsetq_lane_u32::<0>(u32::from_be_bytes(lt1), zero), zero),
        ];
        let z1 = d1p.digest_2x(kp, &outer, vals);
        let z0 = d0p.digest_2x(kp, &outer, vals);
        if first_filter.pass_top32(vgetq_lane_u32::<0>(z0[0].0), vgetq_lane_u32::<0>(z1[0].0)) {
            check_epoch_cold(ctx, k0, lt0, z1[0], z0[0], out);
        }
        if k1 < b
            && first_filter.pass_top32(vgetq_lane_u32::<0>(z0[1].0), vgetq_lane_u32::<0>(z1[1].0))
        {
            check_epoch_cold(ctx, k1, lt1, z1[1], z0[1], out);
        }
        k = k.saturating_add(2);
    }
}

/// Mode 2 (legacy nonce) on ARMv8 SHA-2.
pub(crate) unsafe fn legacy_nonce(
    job: &Job,
    n: &LegacyNonce,
    w: &ArmFast,
    v: &ArmFast,
    filter: &Filter,
    a: u64,
    b: u64,
    out: &mut Vec<Hit>,
) {
    legacy_nonce_2x(job, n, w, v, filter, a, b, out);
}

#[cold]
#[inline(never)]
#[target_feature(enable = "neon,sha2")]
unsafe fn check_legacy_cold(
    job: &Job,
    k: u64,
    z1: (uint32x4_t, uint32x4_t),
    z0: (uint32x4_t, uint32x4_t),
    out: &mut Vec<Hit>,
) {
    let Some(win) = job.windows.first() else {
        return;
    };
    let z0b = state_to_bytes(z0.0, z0.1);
    let z1b = state_to_bytes(z1.0, z1.1);
    if let Some(kid) = job.check(win, &z0b, &z1b) {
        out.push(Hit { index: k, kid });
    }
}

#[target_feature(enable = "neon,sha2")]
unsafe fn legacy_nonce_2x(
    job: &Job,
    n: &LegacyNonce,
    w: &ArmFast,
    v: &ArmFast,
    filter: &Filter,
    a: u64,
    b: u64,
    out: &mut Vec<Hit>,
) {
    let kp = K256.as_ptr();
    let outer = OuterPre::new(kp);
    let wp = TplPre::new(w, kp);
    let vp = TplPre::new(v, kp);
    let m3 = vsetq_lane_u32::<3>(320, vdupq_n_u32(0));
    let wk3 = vaddq_u32(m3, kq(kp, 3));
    let mut np = NoncePreMem::zeroed();
    NoncePreMem::build(&n.seed, kp, &mut np);
    let mut k = a;
    while k < b {
        let k0 = k;
        let k1 = k.saturating_add(1);
        let nonces = np.nonces_2x(kp, outer.iv_a, outer.iv_e, m3, wk3, k0, k1);
        let z1 = wp.digest_2x(kp, &outer, nonces);
        let z0 = vp.digest_2x(kp, &outer, nonces);
        if filter.pass_top32(vgetq_lane_u32::<0>(z0[0].0), vgetq_lane_u32::<0>(z1[0].0)) {
            check_legacy_cold(job, k0, z1[0], z0[0], out);
        }
        if k1 < b
            && k1 != k0
            && filter.pass_top32(vgetq_lane_u32::<0>(z0[1].0), vgetq_lane_u32::<0>(z1[1].0))
        {
            check_legacy_cold(job, k1, z1[1], z0[1], out);
        }
        k = k.saturating_add(2);
    }
}

/// Inline streaming SHA-256 state for subset prefix tracking, staying inside `neon,sha2` without
/// cross-target-feature calls or runtime `backend()` checks.
struct ArmSha {
    st: (uint32x4_t, uint32x4_t),
    buf: [u8; 64],
    buf_len: usize,
    total: usize,
}

impl ArmSha {
    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn from_state(state: [u32; 8], total: usize) -> Self {
        Self {
            st: (vld1q_u32(state.as_ptr()), vld1q_u32(state.as_ptr().add(4))),
            buf: [0u8; 64],
            buf_len: 0,
            total,
        }
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn update(&mut self, kp: *const u32, mut data: &[u8]) {
        self.total += data.len();
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len < 64 {
                return;
            }
            self.st = compress_block_1x(kp, self.st, &self.buf);
            self.buf_len = 0;
        }
        let (blocks, rest) = data.as_chunks::<64>();
        for block in blocks {
            self.st = compress_block_1x(kp, self.st, block);
        }
        self.buf[..rest.len()].copy_from_slice(rest);
        self.buf_len = rest.len();
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    unsafe fn finalize_inner(
        &self,
        kp: *const u32,
        tail1: &[u8],
        tail2: &[u8],
    ) -> (uint32x4_t, uint32x4_t) {
        let mut h = Self {
            st: self.st,
            buf: self.buf,
            buf_len: self.buf_len,
            total: self.total,
        };
        h.update(kp, tail1);
        h.update(kp, tail2);
        let bits = (h.total as u64).wrapping_mul(8);
        let mut pad = [0u8; 72];
        pad[0] = 0x80;
        let zeros = (55usize.wrapping_sub(h.buf_len)) % 64;
        pad[1 + zeros..9 + zeros].copy_from_slice(&bits.to_be_bytes());
        h.update(kp, &pad[..9 + zeros]);
        h.st
    }
}

#[inline]
#[target_feature(enable = "neon,sha2")]
unsafe fn subset_prefix(kp: *const u32, s: &LegacySubset, sub: &[usize]) -> (ArmSha, usize) {
    let head_len = s.head.len();
    let pos = |c: usize| s.pos.get(c).copied().unwrap_or(0) as usize;
    let first = sub.first().copied().unwrap_or(0);
    let at = s.mid_at.get(first).copied().unwrap_or(0) as usize;
    let mut h = ArmSha::from_state(s.mid.get(first).copied().unwrap_or(IV), at);
    let mut cursor = at;
    if cursor < head_len {
        h.update(kp, s.head.get(cursor..).unwrap_or_default());
        cursor = head_len;
    }
    let mut bo = cursor - head_len;
    for c in sub.iter().take(sub.len().saturating_sub(1)) {
        h.update(kp, s.base.get(bo..pos(*c)).unwrap_or_default());
        bo = pos(*c) + PUSH;
    }
    let last = pos(sub.last().copied().unwrap_or(0));
    h.update(kp, s.base.get(bo..last).unwrap_or_default());
    (h, last)
}

struct SubsetBatch {
    ranks: [u64; 2],
    states: [(uint32x4_t, uint32x4_t); 2],
    blocks: [[u8; 64]; 2],
    has_partial: [bool; 2],
    block_idx: [usize; 2],
    len: usize,
}

#[inline]
#[target_feature(enable = "neon,sha2")]
unsafe fn subset_flush(
    kp: *const u32,
    job: &Job,
    s: &LegacySubset,
    x: &Suffix,
    win: &Window,
    filter: &Filter,
    outer: &OuterPre,
    z0_top: u32,
    batch: &mut SubsetBatch,
    out: &mut Vec<Hit>,
) {
    if batch.len == 0 {
        return;
    }
    if batch.len == 1 {
        batch.states[1] = batch.states[0];
        batch.blocks[1] = batch.blocks[0];
        batch.has_partial[1] = batch.has_partial[0];
        batch.block_idx[1] = batch.block_idx[0];
    }
    let mut st = batch.states;
    if batch.has_partial[0] && batch.has_partial[1] {
        st = compress_blocks_2x(kp, st, &batch.blocks[0], &batch.blocks[1]);
    } else if batch.has_partial[0] {
        st[0] = compress_block_1x(kp, st[0], &batch.blocks[0]);
    } else if batch.has_partial[1] {
        st[1] = compress_block_1x(kp, st[1], &batch.blocks[1]);
    }
    let end = x.from + x.kw.len();
    let shared_from = batch.block_idx[0].max(batch.block_idx[1]).min(end);
    for (st_l, &bi) in st.iter_mut().zip(&batch.block_idx) {
        if bi < shared_from {
            for kw in
                x.kw.get(bi - x.from..shared_from - x.from)
                    .unwrap_or_default()
            {
                *st_l = compress_kw_1x(*st_l, kw);
            }
        }
    }
    for kw in x.kw.get(shared_from - x.from..).unwrap_or_default() {
        st = compress_kw_2x(st, kw);
    }
    let z1 = outer.hash_2x(kp, st[0].0, st[0].1, st[1].0, st[1].1);
    for (&z, &rank) in z1.iter().zip(&batch.ranks).take(batch.len) {
        let z1_top = vgetq_lane_u32::<0>(z.0);
        if filter.pass_top32(z0_top, z1_top) {
            let z1b = state_to_bytes(z.0, z.1);
            if let Some(kid) = job.check(win, &s.z0, &z1b) {
                out.push(Hit { index: rank, kid });
            }
        }
    }
    batch.len = 0;
}

/// Mode 3 (legacy subset) on ARMv8 SHA-2: zero-spill 2-lane batching for partial blocks,
/// suffix `kw` blocks, and outer `sha256_of_32`, with inlined NEON prefix updates.
#[target_feature(enable = "neon,sha2")]
pub(crate) unsafe fn subset(
    job: &Job,
    s: &LegacySubset,
    x: &Suffix,
    filter: &Filter,
    a: u64,
    b: u64,
    out: &mut Vec<Hit>,
) {
    if a >= b {
        return;
    }
    let n = s.pos.len();
    let t = s.picks as usize;
    let (Some(mut sub), Some(win)) = (unrank(a, n, t), job.windows.first()) else {
        return;
    };
    let kp = K256.as_ptr();
    let pos = |c: usize| s.pos.get(c).copied().unwrap_or(0) as usize;
    let outer = OuterPre::new(kp);
    let z0_top = u32::from_be_bytes([s.z0[0], s.z0[1], s.z0[2], s.z0[3]]);
    let (mut run, mut run_at) = subset_prefix(kp, s, &sub);
    let mut r = a;
    let mut batch = SubsetBatch {
        ranks: [0; 2],
        states: [(outer.iv_a, outer.iv_e); 2],
        blocks: [[0; 64]; 2],
        has_partial: [false; 2],
        block_idx: [0; 2],
        len: 0,
    };

    loop {
        let at = run.total;
        let need = (64 - at % 64) % 64;
        if at + need <= x.len
            && (at + need) / 64 >= x.from
            && (need == 0 || run.buf_len + need == 64)
        {
            let idx = batch.len;
            batch.ranks[idx] = r;
            batch.states[idx] = run.st;
            if need == 0 {
                batch.has_partial[idx] = false;
                batch.block_idx[idx] = at / 64;
            } else {
                let mut blk = [0u8; 64];
                blk[..run.buf_len].copy_from_slice(&run.buf[..run.buf_len]);
                blk[run.buf_len..].copy_from_slice(&x.full[at..at + need]);
                batch.blocks[idx] = blk;
                batch.has_partial[idx] = true;
                batch.block_idx[idx] = (at + need) / 64;
            }
            batch.len += 1;
            if batch.len == 2 {
                subset_flush(kp, job, s, x, win, filter, &outer, z0_top, &mut batch, out);
            }
        } else {
            let inner =
                run.finalize_inner(kp, s.base.get(run_at + PUSH..).unwrap_or_default(), &s.tail);
            let z1 = outer.hash_2x(kp, inner.0, inner.1, inner.0, inner.1)[0];
            if filter.pass_top32(z0_top, vgetq_lane_u32::<0>(z1.0)) {
                let z1b = state_to_bytes(z1.0, z1.1);
                if let Some(kid) = job.check(win, &s.z0, &z1b) {
                    out.push(Hit { index: r, kid });
                }
            }
        }
        r += 1;
        if r >= b {
            break;
        }
        let last = t - 1;
        if let Some(c) = sub.get_mut(last).filter(|c| **c + 1 < n) {
            run.update(kp, s.base.get(pos(*c)..pos(*c + 1)).unwrap_or_default());
            *c += 1;
            run_at = pos(*c);
        } else {
            if !crate::reference::next_combination(&mut sub, n) {
                break;
            }
            (run, run_at) = subset_prefix(kp, s, &sub);
        }
    }
    subset_flush(kp, job, s, x, win, filter, &outer, z0_top, &mut batch, out);
}

#[cfg(test)]
mod tests {
    use super::ArmFast;
    use crate::job::Template;

    fn template(slot: u32, fill: u8) -> Template {
        let mut tail: Vec<u8> = (0..150u8).map(|i| i.wrapping_mul(29) ^ 0x5a).collect();
        let s = slot as usize;
        tail[s..s + 32].fill(fill);
        Template {
            mid: [7; 8],
            skip: 64,
            total: 64 + 150,
            slot,
            tail,
        }
    }

    /// A decoded template whose slot bytes are not zero builds the same schedules as one whose slot is zero, so the
    /// hot loop's OR splice never sees the old bytes. Slots that cross a 64-byte block are included. ArmFast is
    /// also built for every such template, so the ARM path is the one the search tests exercise on ARM.
    #[test]
    fn a_dirty_slot_builds_the_same_plan_as_a_clean_one() {
        for slot in [0u32, 8, 31, 32, 33, 42, 63] {
            let clean = ArmFast::new(&template(slot, 0)).expect("ARM plan for a clean slot");
            let dirty = ArmFast::new(&template(slot, 0xff)).expect("ARM plan for a dirty slot");
            assert_eq!(clean.head_len, dirty.head_len, "slot {slot}");
            assert_eq!(clean.head_words, dirty.head_words, "slot {slot}");
            assert_eq!(clean.kw, dirty.kw, "slot {slot}");
        }
    }

    /// A slot that leaves the tail or starts past the first block gets no ARM plan, and the portable path runs.
    #[test]
    fn a_slot_out_of_reach_gets_no_arm_plan() {
        let mut t = template(8, 0);
        t.slot = 64;
        assert!(ArmFast::new(&t).is_none());
        t.slot = 130;
        assert!(ArmFast::new(&t).is_none());
    }
}
