//! Register-resident, unrolled x86-64 SHA-NI hot loop for Mode 5 (`two-level` epoch) and 4-byte
//! slot scanning (`nLockTime` at `pre.len() - 8` or `0x81` `nSequence` at `pre.len() - 44`).
//!
//! Mirrors `fast_arm.rs` for x86-64 CPUs with SHA extensions (`sha,sse2,ssse3,sse4.1`):
//! - Runs 2 interleaved lanes (14 live XMM registers <= 16 XMM architectural registers, eliminating the
//!   28-register stack spilling of the generic 4-lane `compress_n`).
//! - Precomputes `skip_quads = slot / 16` quads (0..12 rounds) and `sha256msg1` terms once per scan.
//! - Feeds the inner SHA-256 `(abef, cdgh)` state straight into the outer SHA-256 via 4 XMM shuffles
//!   with zero stack round-trips or byte swaps.
//! - Extracts `H[0]` directly from lane 3 of `abef` for `first_filter.pass_top32`.

#![cfg(target_arch = "x86_64")]
#![allow(
    unsafe_code,
    reason = "x86-64 SHA-NI intrinsics; only called after backend() confirmed ShaNi"
)]
#![allow(
    clippy::indexing_slicing,
    reason = "fixed 2-lane, 4-quad, and 64-word SHA-256 tables indexed by constant or checked bounds"
)]
#![allow(
    clippy::too_many_arguments,
    reason = "register-resident hot loop passes preloaded template parts without indirection"
)]
#![allow(
    clippy::cast_ptr_alignment,
    reason = "every load and store uses unaligned _mm_loadu_si128 / _mm_storeu_si128"
)]

use std::arch::x86_64::{
    __m128i, _mm_add_epi32, _mm_alignr_epi8, _mm_blend_epi16, _mm_extract_epi32, _mm_loadu_si128,
    _mm_or_si128, _mm_set_epi32, _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32,
    _mm_shuffle_epi32, _mm_storeu_si128,
};
use std::sync::atomic::{AtomicU64, Ordering};

use zeroize::{Zeroize, Zeroizing};

use crate::fast::{EpochFast, Filter};
use crate::job::{Hit, Job, PinsEpoch, Template};
use crate::sha256::{state_bytes, Kw, IV, K256};

/// Mode 5 template laid out as big-endian `u32` words for register-resident x86-64 SHA-NI.
pub(crate) struct X86EpochFast {
    mid: [u32; 8],
    slot: usize,
    head_len: usize,
    head_words: [[u32; 16]; 2],
    kw: Vec<Kw>,
}

impl X86EpochFast {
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
            head_len: var,
            head_words,
            kw,
        })
    }

    pub(crate) fn new(t: &Template, value: &[u8; 32]) -> Option<Self> {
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
            head_len: var,
            head_words,
            kw,
        })
    }

    /// Evaluate single 4-byte LE value (for secondary gates / cold verification).
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    pub(crate) unsafe fn digest_one(&self, val_le: [u8; 4]) -> [u8; 32] {
        let kp = K256.as_ptr().cast::<__m128i>();
        let outer = OuterPre::new(kp);
        let tp = TplPre::new(self, kp);
        let be = u32::from_be_bytes(val_le);
        let out = tp.digest_2x(kp, &outer, be, be);
        state_to_bytes(out[0].0, out[0].1)
    }

    /// Scan `k in [a, b)` for a star pair `(d_tight, d_hub)` where `val(k) = ((k as u32) ^ xor_mask) | or_mask`,
    /// calling `on_hit(k, val_le, z_tight, z_hub)` whenever `filter.pass_top32(z_hub_top, z_tight_top)` fires.
    /// Stops early if `on_hit` returns `true` or `k` reaches `best_k`. Returns tries scanned.
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    pub(crate) unsafe fn scan_pair_4byte<F>(
        d_tight: &Self,
        d_hub: &Self,
        filter: &Filter,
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
        let kp = K256.as_ptr().cast::<__m128i>();
        let outer = OuterPre::new(kp);
        let dtp = TplPre::new(d_tight, kp);
        let dhp = TplPre::new(d_hub, kp);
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
            let le0 = ((u32::try_from(k0).unwrap_or(u32::MAX) ^ xor_mask) | or_mask).to_le_bytes();
            let le1 = ((u32::try_from(k1).unwrap_or(u32::MAX) ^ xor_mask) | or_mask).to_le_bytes();
            let be0 = u32::from_be_bytes(le0);
            let be1 = u32::from_be_bytes(le1);
            let zt = dtp.digest_2x(kp, &outer, be0, be1);
            let zh = dhp.digest_2x(kp, &outer, be0, be1);
            scanned += if k1 < b { 2 } else { 1 };
            if filter.pass_top32(
                _mm_extract_epi32(zh[0].0, 3).cast_unsigned(),
                _mm_extract_epi32(zt[0].0, 3).cast_unsigned(),
            ) {
                let ztb = state_to_bytes(zt[0].0, zt[0].1);
                let zhb = state_to_bytes(zh[0].0, zh[0].1);
                if on_hit(k0, le0, ztb, zhb) {
                    return scanned;
                }
            }
            if k1 < b
                && filter.pass_top32(
                    _mm_extract_epi32(zh[1].0, 3).cast_unsigned(),
                    _mm_extract_epi32(zt[1].0, 3).cast_unsigned(),
                )
            {
                let ztb = state_to_bytes(zt[1].0, zt[1].1);
                let zhb = state_to_bytes(zh[1].0, zh[1].1);
                if on_hit(k1, le1, ztb, zhb) {
                    return scanned;
                }
            }
            k = k.saturating_add(2);
        }
        scanned
    }
}

impl Drop for X86EpochFast {
    fn drop(&mut self) {
        self.mid.zeroize();
        self.head_words.zeroize();
        self.kw.zeroize();
    }
}

#[inline]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn load_state(state: &[u32; 8]) -> (__m128i, __m128i) {
    let s = state.as_ptr().cast::<__m128i>();
    let cdab = _mm_shuffle_epi32(_mm_loadu_si128(s), 0xB1);
    let efgh = _mm_shuffle_epi32(_mm_loadu_si128(s.add(1)), 0x1B);
    (
        _mm_alignr_epi8(cdab, efgh, 8),
        _mm_blend_epi16(efgh, cdab, 0xF0),
    )
}

#[inline]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn state_to_words(abef: __m128i, cdgh: __m128i) -> (__m128i, __m128i) {
    let feba = _mm_shuffle_epi32(abef, 0x1B);
    let dchg = _mm_shuffle_epi32(cdgh, 0xB1);
    (
        _mm_blend_epi16(feba, dchg, 0xF0),
        _mm_alignr_epi8(dchg, feba, 8),
    )
}

#[inline]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn state_to_bytes(abef: __m128i, cdgh: __m128i) -> [u8; 32] {
    let (abcd, efgh) = state_to_words(abef, cdgh);
    let mut s = [0u32; 8];
    let p = s.as_mut_ptr().cast::<__m128i>();
    _mm_storeu_si128(p, abcd);
    _mm_storeu_si128(p.add(1), efgh);
    state_bytes(&s)
}

#[inline]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn kq(kp: *const __m128i, q: usize) -> __m128i {
    _mm_loadu_si128(kp.add(q))
}

#[inline]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn quad(abef: &mut __m128i, cdgh: &mut __m128i, wk: __m128i) {
    *cdgh = _mm_sha256rnds2_epu32(*cdgh, *abef, wk);
    *abef = _mm_sha256rnds2_epu32(*abef, *cdgh, _mm_shuffle_epi32(wk, 0x0E));
}

#[inline]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn sched(m0: __m128i, m1: __m128i, m2: __m128i, m3: __m128i) -> __m128i {
    _mm_sha256msg2_epu32(
        _mm_add_epi32(_mm_sha256msg1_epu32(m0, m1), _mm_alignr_epi8(m3, m2, 4)),
        m3,
    )
}

macro_rules! tail_quads_2x {
    (
        $kp:expr,
        $a0:expr, $c0:expr, $m00:expr, $m01:expr, $m02:expr, $m03:expr,
        $a1:expr, $c1:expr, $m10:expr, $m11:expr, $m12:expr, $m13:expr
    ) => {{
        macro_rules! step_sched {
            ($q:expr, $u0:expr, $v0:expr, $x0:expr, $y0:expr, $u1:expr, $v1:expr, $x1:expr, $y1:expr) => {{
                let k = kq($kp, $q);
                quad(&mut $a0, &mut $c0, _mm_add_epi32($u0, k));
                quad(&mut $a1, &mut $c1, _mm_add_epi32($u1, k));
                $u0 = sched($u0, $v0, $x0, $y0);
                $u1 = sched($u1, $v1, $x1, $y1);
            }};
        }
        macro_rules! step_only {
            ($q:expr, $u0:expr, $u1:expr) => {{
                let k = kq($kp, $q);
                quad(&mut $a0, &mut $c0, _mm_add_epi32($u0, k));
                quad(&mut $a1, &mut $c1, _mm_add_epi32($u1, k));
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

struct OuterPre {
    iv_ab: __m128i,
    iv_cd: __m128i,
    m2: __m128i,
    m3: __m128i,
    wk2: __m128i,
    wk3: __m128i,
    msg1_23: __m128i,
}

impl OuterPre {
    #[inline]
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    unsafe fn new(kp: *const __m128i) -> Self {
        let (iv_ab, iv_cd) = load_state(&IV);
        let m2 = _mm_set_epi32(0, 0, 0, i32::MIN);
        let m3 = _mm_set_epi32(256, 0, 0, 0);
        let wk2 = _mm_add_epi32(m2, kq(kp, 2));
        let wk3 = _mm_add_epi32(m3, kq(kp, 3));
        let msg1_23 = _mm_sha256msg1_epu32(m2, m3);
        Self {
            iv_ab,
            iv_cd,
            m2,
            m3,
            wk2,
            wk3,
            msg1_23,
        }
    }

    #[inline]
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    unsafe fn hash_2x(
        &self,
        kp: *const __m128i,
        mut m00: __m128i,
        mut m01: __m128i,
        mut m10: __m128i,
        mut m11: __m128i,
    ) -> [(__m128i, __m128i); 2] {
        let (mut a0, mut c0) = (self.iv_ab, self.iv_cd);
        let (mut a1, mut c1) = (self.iv_ab, self.iv_cd);
        let k0 = kq(kp, 0);
        quad(&mut a0, &mut c0, _mm_add_epi32(m00, k0));
        quad(&mut a1, &mut c1, _mm_add_epi32(m10, k0));
        m00 = sched(m00, m01, self.m2, self.m3);
        m10 = sched(m10, m11, self.m2, self.m3);
        let k1 = kq(kp, 1);
        quad(&mut a0, &mut c0, _mm_add_epi32(m01, k1));
        quad(&mut a1, &mut c1, _mm_add_epi32(m11, k1));
        m01 = sched(m01, self.m2, self.m3, m00);
        m11 = sched(m11, self.m2, self.m3, m10);
        quad(&mut a0, &mut c0, self.wk2);
        quad(&mut a1, &mut c1, self.wk2);
        let mut m02 = _mm_sha256msg2_epu32(
            _mm_add_epi32(self.msg1_23, _mm_alignr_epi8(m01, m00, 4)),
            m01,
        );
        let mut m12 = _mm_sha256msg2_epu32(
            _mm_add_epi32(self.msg1_23, _mm_alignr_epi8(m11, m10, 4)),
            m11,
        );
        quad(&mut a0, &mut c0, self.wk3);
        quad(&mut a1, &mut c1, self.wk3);
        let mut m03 = sched(self.m3, m00, m01, m02);
        let mut m13 = sched(self.m3, m10, m11, m12);
        tail_quads_2x!(kp, a0, c0, m00, m01, m02, m03, a1, c1, m10, m11, m12, m13);
        [
            (_mm_add_epi32(a0, self.iv_ab), _mm_add_epi32(c0, self.iv_cd)),
            (_mm_add_epi32(a1, self.iv_ab), _mm_add_epi32(c1, self.iv_cd)),
        ]
    }
}

struct TplPre<'a> {
    mid_ab: __m128i,
    mid_cd: __m128i,
    pre_ab: __m128i,
    pre_cd: __m128i,
    skip_quads: usize,
    q: usize,
    r: usize,
    head_len: usize,
    b0: [__m128i; 4],
    b1: [__m128i; 4],
    msg1_01: __m128i,
    msg1_12: __m128i,
    b1_wk1: __m128i,
    b1_wk2: __m128i,
    b1_wk3: __m128i,
    b1_msg1_12: __m128i,
    b1_msg1_23: __m128i,
    kw: &'a [Kw],
}

impl<'a> TplPre<'a> {
    #[inline]
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    unsafe fn new(t: &'a X86EpochFast, kp: *const __m128i) -> Self {
        let (mid_ab, mid_cd) = load_state(&t.mid);
        let p0 = t.head_words[0].as_ptr().cast::<__m128i>();
        let p1 = t.head_words[1].as_ptr().cast::<__m128i>();
        let b0 = [
            _mm_loadu_si128(p0),
            _mm_loadu_si128(p0.add(1)),
            _mm_loadu_si128(p0.add(2)),
            _mm_loadu_si128(p0.add(3)),
        ];
        let b1 = [
            _mm_loadu_si128(p1),
            _mm_loadu_si128(p1.add(1)),
            _mm_loadu_si128(p1.add(2)),
            _mm_loadu_si128(p1.add(3)),
        ];
        let skip_quads = t.slot / 16;
        let (mut pre_ab, mut pre_cd) = (mid_ab, mid_cd);
        if skip_quads >= 1 {
            quad(&mut pre_ab, &mut pre_cd, _mm_add_epi32(b0[0], kq(kp, 0)));
        }
        if skip_quads >= 2 {
            quad(&mut pre_ab, &mut pre_cd, _mm_add_epi32(b0[1], kq(kp, 1)));
        }
        if skip_quads >= 3 {
            quad(&mut pre_ab, &mut pre_cd, _mm_add_epi32(b0[2], kq(kp, 2)));
        }
        let msg1_01 = _mm_sha256msg1_epu32(b0[0], b0[1]);
        let msg1_12 = _mm_sha256msg1_epu32(b0[1], b0[2]);
        let b1_wk1 = _mm_add_epi32(b1[1], kq(kp, 1));
        let b1_wk2 = _mm_add_epi32(b1[2], kq(kp, 2));
        let b1_wk3 = _mm_add_epi32(b1[3], kq(kp, 3));
        let b1_msg1_12 = _mm_sha256msg1_epu32(b1[1], b1[2]);
        let b1_msg1_23 = _mm_sha256msg1_epu32(b1[2], b1[3]);
        Self {
            mid_ab,
            mid_cd,
            pre_ab,
            pre_cd,
            skip_quads,
            q: t.slot / 4,
            r: t.slot % 4,
            head_len: t.head_len,
            b0,
            b1,
            msg1_01,
            msg1_12,
            b1_wk1,
            b1_wk2,
            b1_wk3,
            b1_msg1_12,
            b1_msg1_23,
            kw: &t.kw,
        }
    }

    /// Splice 4-byte `lt_be` into `b0` (and optional `sv1` into `b1[0]` lane 0 when `q == 15 && r != 0`).
    #[inline]
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    unsafe fn splice_b0(&self, lt_be: u32) -> ([__m128i; 4], u32) {
        let (sv0, sv1) = if self.r == 0 {
            (lt_be, 0u32)
        } else {
            let sh = 8 * self.r;
            (lt_be >> sh, lt_be << (32 - sh))
        };
        let mut m = self.b0;
        let q = self.q;
        let qi = q / 4;
        let ql = q % 4;
        let mask0 = match ql {
            0 => _mm_set_epi32(0, 0, sv1.cast_signed(), sv0.cast_signed()),
            1 => _mm_set_epi32(0, sv1.cast_signed(), sv0.cast_signed(), 0),
            2 => _mm_set_epi32(sv1.cast_signed(), sv0.cast_signed(), 0, 0),
            _ => _mm_set_epi32(sv0.cast_signed(), 0, 0, 0),
        };
        m[qi] = _mm_or_si128(m[qi], mask0);
        if ql == 3 && sv1 != 0 && qi + 1 < 4 {
            m[qi + 1] = _mm_or_si128(m[qi + 1], _mm_set_epi32(0, 0, 0, sv1.cast_signed()));
        }
        (m, if q == 15 { sv1 } else { 0 })
    }

    #[inline]
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    unsafe fn b0_2x(
        &self,
        kp: *const __m128i,
        b0: [__m128i; 4],
        b1: [__m128i; 4],
    ) -> [(__m128i, __m128i); 2] {
        let [mut m00, mut m01, mut m02, mut m03] = b0;
        let [mut m10, mut m11, mut m12, mut m13] = b1;
        let (mut a0, mut c0) = (self.pre_ab, self.pre_cd);
        let (mut a1, mut c1) = (self.pre_ab, self.pre_cd);
        match self.skip_quads {
            0 => {
                let k0 = kq(kp, 0);
                quad(&mut a0, &mut c0, _mm_add_epi32(m00, k0));
                quad(&mut a1, &mut c1, _mm_add_epi32(m10, k0));
                m00 = sched(m00, m01, m02, m03);
                m10 = sched(m10, m11, m12, m13);
                let k1 = kq(kp, 1);
                quad(&mut a0, &mut c0, _mm_add_epi32(m01, k1));
                quad(&mut a1, &mut c1, _mm_add_epi32(m11, k1));
                m01 = sched(m01, m02, m03, m00);
                m11 = sched(m11, m12, m13, m10);
                let k2 = kq(kp, 2);
                quad(&mut a0, &mut c0, _mm_add_epi32(m02, k2));
                quad(&mut a1, &mut c1, _mm_add_epi32(m12, k2));
                m02 = sched(m02, m03, m00, m01);
                m12 = sched(m12, m13, m10, m11);
            }
            1 => {
                m00 = sched(m00, m01, m02, m03);
                m10 = sched(m10, m11, m12, m13);
                let k1 = kq(kp, 1);
                quad(&mut a0, &mut c0, _mm_add_epi32(m01, k1));
                quad(&mut a1, &mut c1, _mm_add_epi32(m11, k1));
                m01 = sched(m01, m02, m03, m00);
                m11 = sched(m11, m12, m13, m10);
                let k2 = kq(kp, 2);
                quad(&mut a0, &mut c0, _mm_add_epi32(m02, k2));
                quad(&mut a1, &mut c1, _mm_add_epi32(m12, k2));
                m02 = sched(m02, m03, m00, m01);
                m12 = sched(m12, m13, m10, m11);
            }
            2 => {
                m00 = _mm_sha256msg2_epu32(
                    _mm_add_epi32(self.msg1_01, _mm_alignr_epi8(m03, m02, 4)),
                    m03,
                );
                m10 = _mm_sha256msg2_epu32(
                    _mm_add_epi32(self.msg1_01, _mm_alignr_epi8(m13, m12, 4)),
                    m13,
                );
                m01 = sched(m01, m02, m03, m00);
                m11 = sched(m11, m12, m13, m10);
                let k2 = kq(kp, 2);
                quad(&mut a0, &mut c0, _mm_add_epi32(m02, k2));
                quad(&mut a1, &mut c1, _mm_add_epi32(m12, k2));
                m02 = sched(m02, m03, m00, m01);
                m12 = sched(m12, m13, m10, m11);
            }
            _ => {
                m00 = _mm_sha256msg2_epu32(
                    _mm_add_epi32(self.msg1_01, _mm_alignr_epi8(m03, m02, 4)),
                    m03,
                );
                m10 = _mm_sha256msg2_epu32(
                    _mm_add_epi32(self.msg1_01, _mm_alignr_epi8(m13, m12, 4)),
                    m13,
                );
                m01 = _mm_sha256msg2_epu32(
                    _mm_add_epi32(self.msg1_12, _mm_alignr_epi8(m00, m03, 4)),
                    m00,
                );
                m11 = _mm_sha256msg2_epu32(
                    _mm_add_epi32(self.msg1_12, _mm_alignr_epi8(m10, m13, 4)),
                    m10,
                );
                m02 = sched(m02, m03, m00, m01);
                m12 = sched(m12, m13, m10, m11);
            }
        }
        let k3 = kq(kp, 3);
        quad(&mut a0, &mut c0, _mm_add_epi32(m03, k3));
        quad(&mut a1, &mut c1, _mm_add_epi32(m13, k3));
        m03 = sched(m03, m00, m01, m02);
        m13 = sched(m13, m10, m11, m12);
        tail_quads_2x!(kp, a0, c0, m00, m01, m02, m03, a1, c1, m10, m11, m12, m13);
        [
            (
                _mm_add_epi32(a0, self.mid_ab),
                _mm_add_epi32(c0, self.mid_cd),
            ),
            (
                _mm_add_epi32(a1, self.mid_ab),
                _mm_add_epi32(c1, self.mid_cd),
            ),
        ]
    }

    #[inline]
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    unsafe fn b1_2x(
        &self,
        kp: *const __m128i,
        st: [(__m128i, __m128i); 2],
        sv0: u32,
        sv1: u32,
    ) -> [(__m128i, __m128i); 2] {
        let [(a0_0, c0_0), (a1_0, c1_0)] = st;
        let (mut a0, mut c0) = (a0_0, c0_0);
        let (mut a1, mut c1) = (a1_0, c1_0);
        let mut m00 = _mm_or_si128(self.b1[0], _mm_set_epi32(0, 0, 0, sv0.cast_signed()));
        let mut m10 = _mm_or_si128(self.b1[0], _mm_set_epi32(0, 0, 0, sv1.cast_signed()));
        let c_1 = self.b1[1];
        let c_2 = self.b1[2];
        let c_3 = self.b1[3];
        let k0 = kq(kp, 0);
        quad(&mut a0, &mut c0, _mm_add_epi32(m00, k0));
        quad(&mut a1, &mut c1, _mm_add_epi32(m10, k0));
        m00 = sched(m00, c_1, c_2, c_3);
        m10 = sched(m10, c_1, c_2, c_3);
        quad(&mut a0, &mut c0, self.b1_wk1);
        quad(&mut a1, &mut c1, self.b1_wk1);
        let mut m01 = _mm_sha256msg2_epu32(
            _mm_add_epi32(self.b1_msg1_12, _mm_alignr_epi8(m00, c_3, 4)),
            m00,
        );
        let mut m11 = _mm_sha256msg2_epu32(
            _mm_add_epi32(self.b1_msg1_12, _mm_alignr_epi8(m10, c_3, 4)),
            m10,
        );
        quad(&mut a0, &mut c0, self.b1_wk2);
        quad(&mut a1, &mut c1, self.b1_wk2);
        let mut m02 = _mm_sha256msg2_epu32(
            _mm_add_epi32(self.b1_msg1_23, _mm_alignr_epi8(m01, m00, 4)),
            m01,
        );
        let mut m12 = _mm_sha256msg2_epu32(
            _mm_add_epi32(self.b1_msg1_23, _mm_alignr_epi8(m11, m10, 4)),
            m11,
        );
        quad(&mut a0, &mut c0, self.b1_wk3);
        quad(&mut a1, &mut c1, self.b1_wk3);
        let mut m03 = sched(c_3, m00, m01, m02);
        let mut m13 = sched(c_3, m10, m11, m12);
        tail_quads_2x!(kp, a0, c0, m00, m01, m02, m03, a1, c1, m10, m11, m12, m13);
        [
            (_mm_add_epi32(a0, a0_0), _mm_add_epi32(c0, c0_0)),
            (_mm_add_epi32(a1, a1_0), _mm_add_epi32(c1, c1_0)),
        ]
    }

    #[inline]
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    unsafe fn digest_2x(
        &self,
        kp: *const __m128i,
        outer: &OuterPre,
        lt0_be: u32,
        lt1_be: u32,
    ) -> [(__m128i, __m128i); 2] {
        let (b0_0, sp0) = self.splice_b0(lt0_be);
        let (b0_1, sp1) = self.splice_b0(lt1_be);
        let mut st = self.b0_2x(kp, b0_0, b0_1);
        if self.head_len == 2 {
            st = self.b1_2x(kp, st, sp0, sp1);
        }
        for kw in self.kw {
            st = compress_kw_2x(st, kw);
        }
        let (m00, m01) = state_to_words(st[0].0, st[0].1);
        let (m10, m11) = state_to_words(st[1].0, st[1].1);
        outer.hash_2x(kp, m00, m01, m10, m11)
    }
}

#[inline]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn compress_kw_2x(st: [(__m128i, __m128i); 2], kw: &Kw) -> [(__m128i, __m128i); 2] {
    let [(a0_0, c0_0), (a1_0, c1_0)] = st;
    let (mut a0, mut c0) = (a0_0, c0_0);
    let (mut a1, mut c1) = (a1_0, c1_0);
    let p = kw.as_ptr().cast::<__m128i>();
    for q in 0..16 {
        let wk = _mm_loadu_si128(p.add(q));
        quad(&mut a0, &mut c0, wk);
        quad(&mut a1, &mut c1, wk);
    }
    [
        (_mm_add_epi32(a0, a0_0), _mm_add_epi32(c0, c0_0)),
        (_mm_add_epi32(a1, a1_0), _mm_add_epi32(c1, c1_0)),
    ]
}

#[cold]
#[inline(never)]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn check_epoch_cold(
    plan: &crate::fast::Plan,
    job: &Job,
    e: &PinsEpoch,
    digests: &[EpochFast],
    i0: usize,
    k: u64,
    lt: [u8; 4],
    z1: (__m128i, __m128i),
    z0: (__m128i, __m128i),
    out: &mut Vec<Hit>,
) {
    let z0b = state_to_bytes(z0.0, z0.1);
    let z1b = state_to_bytes(z1.0, z1.1);
    if let Some(kid) = plan.epoch_cold(job, e, digests, lt, (i0, z1b, z0b)) {
        out.push(Hit { index: k, kid });
    }
}

/// Mode 5 (`two-level` epoch) on x86-64 SHA-NI: 2 register-resident lanes, early-round skipping,
/// direct inner-to-outer register handoff, and direct `H[0]` top-32 filtering.
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
pub(crate) unsafe fn epoch(
    plan: &crate::fast::Plan,
    job: &Job,
    e: &PinsEpoch,
    d1: &X86EpochFast,
    d0: &X86EpochFast,
    digests: &[EpochFast],
    first_filter: &Filter,
    i0: usize,
    a: u64,
    b: u64,
    out: &mut Vec<Hit>,
) {
    let kp = K256.as_ptr().cast::<__m128i>();
    let outer = OuterPre::new(kp);
    let d1p = TplPre::new(d1, kp);
    let d0p = TplPre::new(d0, kp);
    let b = b.min(crate::spend::EPOCH_TRIES);
    let mut k = a;
    while k < b {
        let k0 = k;
        let k1 = k.saturating_add(1);
        let lt0_le = (u32::try_from(k0).unwrap_or(u32::MAX) ^ e.mask).to_le_bytes();
        let lt1_le = (u32::try_from(k1).unwrap_or(u32::MAX) ^ e.mask).to_le_bytes();
        let z1 = d1p.digest_2x(
            kp,
            &outer,
            u32::from_be_bytes(lt0_le),
            u32::from_be_bytes(lt1_le),
        );
        let z0 = d0p.digest_2x(
            kp,
            &outer,
            u32::from_be_bytes(lt0_le),
            u32::from_be_bytes(lt1_le),
        );
        if first_filter.pass_top32(
            _mm_extract_epi32(z0[0].0, 3).cast_unsigned(),
            _mm_extract_epi32(z1[0].0, 3).cast_unsigned(),
        ) {
            check_epoch_cold(plan, job, e, digests, i0, k0, lt0_le, z1[0], z0[0], out);
        }
        if k1 < b
            && first_filter.pass_top32(
                _mm_extract_epi32(z0[1].0, 3).cast_unsigned(),
                _mm_extract_epi32(z1[1].0, 3).cast_unsigned(),
            )
        {
            check_epoch_cold(plan, job, e, digests, i0, k1, lt1_le, z1[1], z0[1], out);
        }
        k = k.saturating_add(2);
    }
}

#[cfg(test)]
mod tests {
    use super::{state_to_bytes, OuterPre, TplPre, X86EpochFast};
    use crate::job::Template;
    use crate::sha256::{self, K256};
    use std::arch::x86_64::__m128i;

    #[test]
    fn x86_epoch_fast_matches_template_across_all_64_alignments() {
        if sha256::backend() != sha256::Backend::ShaNi {
            return;
        }
        let mut value = [0u8; 32];
        for (i, b) in value.iter_mut().enumerate() {
            *b = u8::try_from(i & 0xff).unwrap().wrapping_mul(37) ^ 0xa5;
        }
        value[24..28].fill(0);
        for rem in 0..64usize {
            let len = 128 + rem;
            let mut pre: Vec<u8> = (0..len)
                .map(|i| u8::try_from(i & 0xff).unwrap().wrapping_mul(19) ^ 0x3c)
                .collect();
            pre[len - 32..].copy_from_slice(&value);
            let tpl = Template::new(&pre, len - 32).unwrap();
            let xf = X86EpochFast::new(&tpl, &value).unwrap();
            let xf4 = X86EpochFast::from_preimage_4byte(&pre, len - 8).unwrap();
            let lt0_le = 0x1234_5678u32.to_le_bytes();
            let lt1_le = 0x9abc_def0u32.to_le_bytes();
            // SAFETY: backend() confirmed ShaNi.
            let (got, got4) = unsafe {
                let kp = K256.as_ptr().cast::<__m128i>();
                let outer = OuterPre::new(kp);
                let tp = TplPre::new(&xf, kp);
                let out = tp.digest_2x(
                    kp,
                    &outer,
                    u32::from_be_bytes(lt0_le),
                    u32::from_be_bytes(lt1_le),
                );
                let g0 = [
                    state_to_bytes(out[0].0, out[0].1),
                    state_to_bytes(out[1].0, out[1].1),
                ];
                let g1 = [xf4.digest_one(lt0_le), xf4.digest_one(lt1_le)];
                (g0, g1)
            };
            for (lane, lt_le) in [lt0_le, lt1_le].iter().enumerate() {
                let mut v = value;
                v[24..28].copy_from_slice(lt_le);
                let want = tpl.digest(&v);
                assert_eq!(got[lane], want, "rem {rem} lane {lane}");
                assert_eq!(
                    got4[lane], want,
                    "rem {rem} lane {lane} from_preimage_4byte"
                );
            }
        }
    }
}
