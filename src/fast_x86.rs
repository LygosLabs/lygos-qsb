//! Register-resident, unrolled x86-64 SHA-NI hot loop for Mode 5 (`two-level` epoch) and 4-byte
//! slot scanning (`nLockTime` at `pre.len() - 8` or `0x81` `nSequence` at `pre.len() - 44`).
//!
//! Runtime-dispatches zero-spill 3-operand VEX (`sha,avx,avx2`) when AVX2 is available, falling
//! back to legacy SSE (`sha,sse2,ssse3,sse4.1`) on any SHA-NI CPU without AVX2:
//! - Runs 2 interleaved lanes (<= 14 live XMM registers <= 16 XMM architectural registers, 0 spills).
//! - Precomputes `Dual52Pre` (`slot == 44`, `0x01` `nLockTime`, skips rounds 0..9 + folds `m4/m5/wk3`),
//!   `Dual8Pre` (`slot == 8`, `0x81` `nSequence`, skips rounds 0..1 + precomputes `wk1..wk3`/`msg1_12/23`),
//!   and `Gate6Pre` (`slot == 6`, single-lane secondary-gate top-32 early reject).
//! - Folds `K256[63] + IV[0]` into `OuterPre::k15_top` lane 3 to extract `H[0]` directly with zero
//!   post-adds.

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
    reason = "AlignedK256 is 64-byte aligned; all template/state loads use unaligned intrinsics"
)]

use std::sync::atomic::AtomicU64;

use zeroize::{Zeroize, Zeroizing};

use crate::fast::{EpochFast, Filter, Stage2};
use crate::job::{Hit, Job, PinsEpoch, Template, Topology};
use crate::sha256::{Kw, IV, K256};

#[repr(C, align(64))]
struct AlignedK256([u32; 64]);

static K256_ALIGNED: AlignedK256 = AlignedK256(K256);

#[inline]
const fn ssig0(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}

#[inline]
const fn ssig1(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}

#[inline]
fn has_avx2() -> bool {
    std::is_x86_feature_detected!("avx") && std::is_x86_feature_detected!("avx2")
}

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

    /// Whether this template matches the Dual-52 layout (`slot == 44`, `head_len == 1`, `kw.is_empty()`):
    /// 4-byte aligned `nLockTime` in word 11 of a single inner compression block.
    #[inline]
    pub(crate) fn is_dual52(&self) -> bool {
        self.slot == 44 && self.head_len == 1 && self.kw.is_empty()
    }

    /// Whether this template matches the `0x81` `nSequence` layout (`slot == 8`, `head_len == 1`,
    /// `kw.is_empty()`): 4-byte aligned `nSequence` in word 2 of a single inner compression block.
    #[inline]
    pub(crate) fn is_dual8(&self) -> bool {
        self.slot == 8 && self.head_len == 1 && self.kw.is_empty()
    }

    /// Whether this template matches the secondary-gate `D_8` layout (`slot == 6`, `head_len == 1`,
    /// `kw.is_empty()`, `q == 1, r == 2`): 4-byte `nLockTime` straddling words 1 and 2 of one block.
    #[inline]
    pub(crate) fn is_gate6(&self) -> bool {
        self.slot == 6 && self.head_len == 1 && self.kw.is_empty()
    }

    /// Evaluate a single 4-byte LE value (for secondary gates / cold verification).
    pub(crate) unsafe fn digest_one(&self, val_le: [u8; 4]) -> [u8; 32] {
        if has_avx2() {
            vex::digest_one(self, val_le)
        } else {
            sse::digest_one(self, val_le)
        }
    }

    /// Scan `k in [a, b)` for a star pair `(d_tight, d_hub)` where `val(k) = ((k as u32) ^ xor_mask) | or_mask`,
    /// filtering with Stage-1 (`filter`), optional Stage-2 (`stage2`), and optional secondary gate (`sec_gate`)
    /// before recomputing full digests and calling `on_hit`. Returns tries scanned.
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
        if has_avx2() {
            vex::scan_pair_4byte(
                d_tight, d_hub, filter, stage2, sec_gate, xor_mask, or_mask, a, b, best_k, on_hit,
            )
        } else {
            sse::scan_pair_4byte(
                d_tight, d_hub, filter, stage2, sec_gate, xor_mask, or_mask, a, b, best_k, on_hit,
            )
        }
    }
}

impl Drop for X86EpochFast {
    fn drop(&mut self) {
        self.mid.zeroize();
        self.head_words.zeroize();
        self.kw.zeroize();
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

/// Mode 5 (`two-level` epoch) on x86-64 SHA-NI: runtime-dispatched zero-spill VEX (`sha,avx,avx2`)
/// with SSE fallback, Dual-52 early-round skipping (`0..9`) + folded `m4/m5/wk3` when
/// `slot == 44 && nb == 1`, L1D-resident 16-bit Stage-1 filter, and Stage-2 + Gate-1 early reject.
pub(crate) unsafe fn epoch(
    plan: &crate::fast::Plan,
    job: &Job,
    e: &PinsEpoch,
    d1: &X86EpochFast,
    d0: &X86EpochFast,
    d_sec: Option<&X86EpochFast>,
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
    if has_avx2() {
        vex::epoch(&ctx, d1, d0, d_sec, first_filter, a, b, out);
    } else {
        sse::epoch(&ctx, d1, d0, d_sec, first_filter, a, b, out);
    }
}

macro_rules! define_shani_kernels {
    ($mod_name:ident, $feat:literal) => {
        mod $mod_name {
            use std::arch::x86_64::{
                __m128i, _mm_add_epi32, _mm_alignr_epi8, _mm_blend_epi16, _mm_cvtsi32_si128,
                _mm_extract_epi32, _mm_load_si128, _mm_loadu_si128, _mm_or_si128, _mm_set_epi32,
                _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32,
                _mm_shuffle_epi32, _mm_slli_si128, _mm_storeu_si128,
            };
            use std::sync::atomic::{AtomicU64, Ordering};

            use super::{ssig0, ssig1, EpochColdCtx, X86EpochFast, K256_ALIGNED};
            use crate::fast::{Filter, Stage2};
            use crate::job::Hit;
            use crate::sha256::{state_bytes, Kw, IV, K256};

            #[inline]
            #[target_feature(enable = $feat)]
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
            #[target_feature(enable = $feat)]
            unsafe fn state_to_words(abef: __m128i, cdgh: __m128i) -> (__m128i, __m128i) {
                let feba = _mm_shuffle_epi32(abef, 0x1B);
                let dchg = _mm_shuffle_epi32(cdgh, 0xB1);
                (
                    _mm_blend_epi16(feba, dchg, 0xF0),
                    _mm_alignr_epi8(dchg, feba, 8),
                )
            }

            #[inline]
            #[target_feature(enable = $feat)]
            pub(super) unsafe fn state_to_bytes(abef: __m128i, cdgh: __m128i) -> [u8; 32] {
                let (abcd, efgh) = state_to_words(abef, cdgh);
                let mut s = [0u32; 8];
                let p = s.as_mut_ptr().cast::<__m128i>();
                _mm_storeu_si128(p, abcd);
                _mm_storeu_si128(p.add(1), efgh);
                state_bytes(&s)
            }

            #[inline]
            #[target_feature(enable = $feat)]
            unsafe fn kq(kp: *const __m128i, q: usize) -> __m128i {
                _mm_load_si128(kp.add(q))
            }

            #[inline]
            #[target_feature(enable = $feat)]
            unsafe fn quad(abef: &mut __m128i, cdgh: &mut __m128i, wk: __m128i) {
                *cdgh = _mm_sha256rnds2_epu32(*cdgh, *abef, wk);
                *abef = _mm_sha256rnds2_epu32(*abef, *cdgh, _mm_shuffle_epi32(wk, 0x0E));
            }

            #[inline]
            #[target_feature(enable = $feat)]
            unsafe fn sched(m0: __m128i, m1: __m128i, m2: __m128i, m3: __m128i) -> __m128i {
                _mm_sha256msg2_epu32(
                    _mm_add_epi32(_mm_sha256msg1_epu32(m0, m1), _mm_alignr_epi8(m3, m2, 4)),
                    m3,
                )
            }

            macro_rules! tail_quads_2x {
                (
                    $kp:expr, $k15:expr,
                    $a0:expr, $c0:expr, $m00:expr, $m01:expr, $m02:expr, $m03:expr,
                    $a1:expr, $c1:expr, $m10:expr, $m11:expr, $m12:expr, $m13:expr
                ) => {{
                    macro_rules! step_sched {
                        ($q:expr, $u0:expr, $v0:expr, $x0:expr, $y0:expr, $u1:expr, $v1:expr, $x1:expr, $y1:expr) => {{
                            let k = kq($kp, $q);
                            let wk0 = _mm_add_epi32($u0, k);
                            let wk1 = _mm_add_epi32($u1, k);
                            $c0 = _mm_sha256rnds2_epu32($c0, $a0, wk0);
                            $c1 = _mm_sha256rnds2_epu32($c1, $a1, wk1);
                            $a0 = _mm_sha256rnds2_epu32($a0, $c0, _mm_shuffle_epi32(wk0, 0x0E));
                            $a1 = _mm_sha256rnds2_epu32($a1, $c1, _mm_shuffle_epi32(wk1, 0x0E));
                            $u0 = sched($u0, $v0, $x0, $y0);
                            $u1 = sched($u1, $v1, $x1, $y1);
                        }};
                    }
                    macro_rules! step_only {
                        ($k:expr, $u0:expr, $u1:expr) => {{
                            let k = $k;
                            let wk0 = _mm_add_epi32($u0, k);
                            let wk1 = _mm_add_epi32($u1, k);
                            $c0 = _mm_sha256rnds2_epu32($c0, $a0, wk0);
                            $c1 = _mm_sha256rnds2_epu32($c1, $a1, wk1);
                            $a0 = _mm_sha256rnds2_epu32($a0, $c0, _mm_shuffle_epi32(wk0, 0x0E));
                            $a1 = _mm_sha256rnds2_epu32($a1, $c1, _mm_shuffle_epi32(wk1, 0x0E));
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
                    step_only!(kq($kp, 12), $m00, $m10);
                    step_only!(kq($kp, 13), $m01, $m11);
                    step_only!(kq($kp, 14), $m02, $m12);
                    step_only!($k15, $m03, $m13);
                }};
            }

            macro_rules! outer_top_2x {
                ($outer:expr, $kp:expr, $m00:expr, $m01:expr, $m10:expr, $m11:expr) => {{
                    let mut m00 = $m00;
                    let mut m01 = $m01;
                    let mut m10 = $m10;
                    let mut m11 = $m11;
                    let (mut a0, mut c0) = ($outer.iv_ab, $outer.iv_cd);
                    let (mut a1, mut c1) = ($outer.iv_ab, $outer.iv_cd);
                    let k0 = kq($kp, 0);
                    let wk0 = _mm_add_epi32(m00, k0);
                    let wk1 = _mm_add_epi32(m10, k0);
                    c0 = _mm_sha256rnds2_epu32(c0, a0, wk0);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, wk1);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, _mm_shuffle_epi32(wk0, 0x0E));
                    a1 = _mm_sha256rnds2_epu32(a1, c1, _mm_shuffle_epi32(wk1, 0x0E));
                    m00 = _mm_sha256msg2_epu32(_mm_sha256msg1_epu32(m00, m01), $outer.m3);
                    m10 = _mm_sha256msg2_epu32(_mm_sha256msg1_epu32(m10, m11), $outer.m3);
                    let k1 = kq($kp, 1);
                    let wk0 = _mm_add_epi32(m01, k1);
                    let wk1 = _mm_add_epi32(m11, k1);
                    c0 = _mm_sha256rnds2_epu32(c0, a0, wk0);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, wk1);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, _mm_shuffle_epi32(wk0, 0x0E));
                    a1 = _mm_sha256rnds2_epu32(a1, c1, _mm_shuffle_epi32(wk1, 0x0E));
                    m01 = sched(m01, $outer.m2, $outer.m3, m00);
                    m11 = sched(m11, $outer.m2, $outer.m3, m10);
                    c0 = _mm_sha256rnds2_epu32(c0, a0, $outer.wk2);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, $outer.wk2);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, $outer.wk2_shuf);
                    a1 = _mm_sha256rnds2_epu32(a1, c1, $outer.wk2_shuf);
                    let mut m02 = _mm_sha256msg2_epu32(
                        _mm_add_epi32($outer.msg1_23, _mm_alignr_epi8(m01, m00, 4)),
                        m01,
                    );
                    let mut m12 = _mm_sha256msg2_epu32(
                        _mm_add_epi32($outer.msg1_23, _mm_alignr_epi8(m11, m10, 4)),
                        m11,
                    );
                    c0 = _mm_sha256rnds2_epu32(c0, a0, $outer.wk3);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, $outer.wk3);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, $outer.wk3_shuf);
                    a1 = _mm_sha256rnds2_epu32(a1, c1, $outer.wk3_shuf);
                    let mut m03 = sched($outer.m3, m00, m01, m02);
                    let mut m13 = sched($outer.m3, m10, m11, m12);
                    tail_quads_2x!(
                        $kp,
                        $outer.k15_top,
                        a0,
                        c0,
                        m00,
                        m01,
                        m02,
                        m03,
                        a1,
                        c1,
                        m10,
                        m11,
                        m12,
                        m13
                    );
                    [
                        _mm_extract_epi32(a0, 3).cast_unsigned(),
                        _mm_extract_epi32(a1, 3).cast_unsigned(),
                    ]
                }};
            }

            #[repr(C, align(16))]
            pub(super) struct OuterPre {
                iv_ab: __m128i,
                iv_cd: __m128i,
                m2: __m128i,
                m3: __m128i,
                wk2: __m128i,
                wk2_shuf: __m128i,
                wk3: __m128i,
                wk3_shuf: __m128i,
                msg1_23: __m128i,
                k15_top: __m128i,
            }

            impl OuterPre {
                #[inline]
                #[target_feature(enable = $feat)]
                pub(super) unsafe fn new(kp: *const __m128i) -> Self {
                    let (iv_ab, iv_cd) = load_state(&IV);
                    let m2 = _mm_set_epi32(0, 0, 0, i32::MIN);
                    let m3 = _mm_set_epi32(256, 0, 0, 0);
                    let wk2 = _mm_add_epi32(m2, kq(kp, 2));
                    let wk3 = _mm_add_epi32(m3, kq(kp, 3));
                    let msg1_23 = _mm_sha256msg1_epu32(m2, m3);
                    let k15_top = _mm_set_epi32(
                        K256[63].wrapping_add(IV[0]).cast_signed(),
                        K256[62].cast_signed(),
                        K256[61].cast_signed(),
                        K256[60].cast_signed(),
                    );
                    Self {
                        iv_ab,
                        iv_cd,
                        m2,
                        m3,
                        wk2,
                        wk2_shuf: _mm_shuffle_epi32(wk2, 0x0E),
                        wk3,
                        wk3_shuf: _mm_shuffle_epi32(wk3, 0x0E),
                        msg1_23,
                        k15_top,
                    }
                }

                #[inline]
                #[target_feature(enable = $feat)]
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
                    let wk0 = _mm_add_epi32(m00, k0);
                    let wk1 = _mm_add_epi32(m10, k0);
                    c0 = _mm_sha256rnds2_epu32(c0, a0, wk0);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, wk1);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, _mm_shuffle_epi32(wk0, 0x0E));
                    a1 = _mm_sha256rnds2_epu32(a1, c1, _mm_shuffle_epi32(wk1, 0x0E));
                    m00 = _mm_sha256msg2_epu32(_mm_sha256msg1_epu32(m00, m01), self.m3);
                    m10 = _mm_sha256msg2_epu32(_mm_sha256msg1_epu32(m10, m11), self.m3);
                    let k1 = kq(kp, 1);
                    let wk0 = _mm_add_epi32(m01, k1);
                    let wk1 = _mm_add_epi32(m11, k1);
                    c0 = _mm_sha256rnds2_epu32(c0, a0, wk0);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, wk1);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, _mm_shuffle_epi32(wk0, 0x0E));
                    a1 = _mm_sha256rnds2_epu32(a1, c1, _mm_shuffle_epi32(wk1, 0x0E));
                    m01 = sched(m01, self.m2, self.m3, m00);
                    m11 = sched(m11, self.m2, self.m3, m10);
                    c0 = _mm_sha256rnds2_epu32(c0, a0, self.wk2);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, self.wk2);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, self.wk2_shuf);
                    a1 = _mm_sha256rnds2_epu32(a1, c1, self.wk2_shuf);
                    let mut m02 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(self.msg1_23, _mm_alignr_epi8(m01, m00, 4)),
                        m01,
                    );
                    let mut m12 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(self.msg1_23, _mm_alignr_epi8(m11, m10, 4)),
                        m11,
                    );
                    c0 = _mm_sha256rnds2_epu32(c0, a0, self.wk3);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, self.wk3);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, self.wk3_shuf);
                    a1 = _mm_sha256rnds2_epu32(a1, c1, self.wk3_shuf);
                    let mut m03 = sched(self.m3, m00, m01, m02);
                    let mut m13 = sched(self.m3, m10, m11, m12);
                    tail_quads_2x!(
                        kp,
                        kq(kp, 15),
                        a0,
                        c0,
                        m00,
                        m01,
                        m02,
                        m03,
                        a1,
                        c1,
                        m10,
                        m11,
                        m12,
                        m13
                    );
                    [
                        (_mm_add_epi32(a0, self.iv_ab), _mm_add_epi32(c0, self.iv_cd)),
                        (_mm_add_epi32(a1, self.iv_ab), _mm_add_epi32(c1, self.iv_cd)),
                    ]
                }

                #[inline]
                #[target_feature(enable = $feat)]
                unsafe fn hash_top_1x(
                    &self,
                    kp: *const __m128i,
                    mut o0: __m128i,
                    mut o1: __m128i,
                ) -> u32 {
                    let (mut a, mut c) = (self.iv_ab, self.iv_cd);
                    quad(&mut a, &mut c, _mm_add_epi32(o0, kq(kp, 0)));
                    o0 = _mm_sha256msg2_epu32(_mm_sha256msg1_epu32(o0, o1), self.m3);
                    quad(&mut a, &mut c, _mm_add_epi32(o1, kq(kp, 1)));
                    o1 = sched(o1, self.m2, self.m3, o0);
                    c = _mm_sha256rnds2_epu32(c, a, self.wk2);
                    a = _mm_sha256rnds2_epu32(a, c, self.wk2_shuf);
                    let o2 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(self.msg1_23, _mm_alignr_epi8(o1, o0, 4)),
                        o1,
                    );
                    c = _mm_sha256rnds2_epu32(c, a, self.wk3);
                    a = _mm_sha256rnds2_epu32(a, c, self.wk3_shuf);
                    let o3 = sched(self.m3, o0, o1, o2);
                    let mut w = [o0, o1, o2, o3];
                    for q in 4..16usize {
                        let idx = q & 3;
                        let k = if q == 15 { self.k15_top } else { kq(kp, q) };
                        quad(&mut a, &mut c, _mm_add_epi32(w[idx], k));
                        if q < 12 {
                            w[idx] = sched(
                                w[idx],
                                w[(idx + 1) & 3],
                                w[(idx + 2) & 3],
                                w[(idx + 3) & 3],
                            );
                        }
                    }
                    _mm_extract_epi32(a, 3).cast_unsigned()
                }
            }

            /// Precomputed Dual-52 (`slot == 44, head_len == 1, kw.is_empty()`) state for 2-lane SHA-NI:
            /// skips rounds `0..9`, folds `m4` and `m5` to 1 instruction each, precomputes `wk3`/`wk3_shuf`.
            #[repr(C, align(16))]
            pub(super) struct Dual52Pre {
                mid_ab: __m128i,
                mid_cd: __m128i,
                pre10_ab: __m128i,
                pre10_cd: __m128i,
                wk2_hi_base: __m128i,
                b0_m2: __m128i,
                b0_m3: __m128i,
                wk3: __m128i,
                wk3_shuf: __m128i,
                c_m4: __m128i,
                c_m5_pre: __m128i,
            }

            impl Drop for Dual52Pre {
                fn drop(&mut self) {
                    // SAFETY: `Dual52Pre` is a plain-old-data `#[repr(C)]` struct of `__m128i` registers;
                    // volatile zero-fill prevents dead-store elimination of epoch SHA-256 midstate words.
                    unsafe {
                        std::ptr::write_volatile(self, std::mem::zeroed());
                    }
                    std::sync::atomic::compiler_fence(Ordering::SeqCst);
                }
            }

            impl Dual52Pre {
                #[inline]
                #[target_feature(enable = $feat)]
                pub(super) unsafe fn new(t: &X86EpochFast, kp: *const __m128i) -> Self {
                    let (mid_ab, mid_cd) = load_state(&t.mid);
                    let w = &t.head_words[0];
                    let p = w.as_ptr().cast::<__m128i>();
                    let m0 = _mm_loadu_si128(p);
                    let m1 = _mm_loadu_si128(p.add(1));
                    let m2 = _mm_loadu_si128(p.add(2));
                    let m3 = _mm_loadu_si128(p.add(3));
                    let (mut ab, mut cd) = (mid_ab, mid_cd);
                    let wk0 = _mm_add_epi32(m0, kq(kp, 0));
                    cd = _mm_sha256rnds2_epu32(cd, ab, wk0);
                    ab = _mm_sha256rnds2_epu32(ab, cd, _mm_shuffle_epi32(wk0, 0x0E));
                    let wk1 = _mm_add_epi32(m1, kq(kp, 1));
                    cd = _mm_sha256rnds2_epu32(cd, ab, wk1);
                    ab = _mm_sha256rnds2_epu32(ab, cd, _mm_shuffle_epi32(wk1, 0x0E));
                    let wk2 = _mm_add_epi32(m2, kq(kp, 2));
                    cd = _mm_sha256rnds2_epu32(cd, ab, wk2);

                    let wk2_hi_base = _mm_set_epi32(
                        0,
                        0,
                        K256[11].cast_signed(),
                        w[10].wrapping_add(K256[10]).cast_signed(),
                    );
                    let wk3 = _mm_add_epi32(m3, kq(kp, 3));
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
                    let c_m4 = _mm_set_epi32(
                        w19.cast_signed(),
                        c18.cast_signed(),
                        w17.cast_signed(),
                        w16.cast_signed(),
                    );
                    let msg1_12 = _mm_sha256msg1_epu32(m1, m2);
                    let w13_16 = _mm_set_epi32(
                        w16.cast_signed(),
                        w[15].cast_signed(),
                        w[14].cast_signed(),
                        w[13].cast_signed(),
                    );
                    let c_m5_pre = _mm_add_epi32(msg1_12, w13_16);
                    Self {
                        mid_ab,
                        mid_cd,
                        pre10_ab: ab,
                        pre10_cd: cd,
                        wk2_hi_base,
                        b0_m2: m2,
                        b0_m3: m3,
                        wk3,
                        wk3_shuf: _mm_shuffle_epi32(wk3, 0x0E),
                        c_m4,
                        c_m5_pre,
                    }
                }

                #[inline(never)]
                #[target_feature(enable = $feat)]
                pub(super) unsafe fn digest_top_2x(
                    &self,
                    kp: *const __m128i,
                    outer: &OuterPre,
                    lt0_be: u32,
                    lt1_be: u32,
                ) -> [u32; 2] {
                    let v0 = _mm_cvtsi32_si128(lt0_be.cast_signed());
                    let v1 = _mm_cvtsi32_si128(lt1_be.cast_signed());
                    let mut c0 = self.pre10_cd;
                    let mut c1 = self.pre10_cd;
                    let mut a0 = _mm_sha256rnds2_epu32(
                        self.pre10_ab,
                        c0,
                        _mm_add_epi32(self.wk2_hi_base, _mm_slli_si128(v0, 4)),
                    );
                    let mut a1 = _mm_sha256rnds2_epu32(
                        self.pre10_ab,
                        c1,
                        _mm_add_epi32(self.wk2_hi_base, _mm_slli_si128(v1, 4)),
                    );
                    let mut m00 = _mm_add_epi32(self.c_m4, _mm_slli_si128(v0, 8));
                    let mut m10 = _mm_add_epi32(self.c_m4, _mm_slli_si128(v1, 8));
                    let mut m01 = _mm_sha256msg2_epu32(self.c_m5_pre, m00);
                    let mut m11 = _mm_sha256msg2_epu32(self.c_m5_pre, m10);
                    let mut m02 = sched(
                        _mm_or_si128(self.b0_m2, _mm_slli_si128(v0, 12)),
                        self.b0_m3,
                        m00,
                        m01,
                    );
                    let mut m12 = sched(
                        _mm_or_si128(self.b0_m2, _mm_slli_si128(v1, 12)),
                        self.b0_m3,
                        m10,
                        m11,
                    );
                    c0 = _mm_sha256rnds2_epu32(c0, a0, self.wk3);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, self.wk3);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, self.wk3_shuf);
                    a1 = _mm_sha256rnds2_epu32(a1, c1, self.wk3_shuf);
                    let mut m03 = sched(self.b0_m3, m00, m01, m02);
                    let mut m13 = sched(self.b0_m3, m10, m11, m12);
                    tail_quads_2x!(
                        kp,
                        kq(kp, 15),
                        a0,
                        c0,
                        m00,
                        m01,
                        m02,
                        m03,
                        a1,
                        c1,
                        m10,
                        m11,
                        m12,
                        m13
                    );
                    let (o00, o01) = state_to_words(
                        _mm_add_epi32(a0, self.mid_ab),
                        _mm_add_epi32(c0, self.mid_cd),
                    );
                    let (o10, o11) = state_to_words(
                        _mm_add_epi32(a1, self.mid_ab),
                        _mm_add_epi32(c1, self.mid_cd),
                    );
                    outer_top_2x!(outer, kp, o00, o01, o10, o11)
                }

                #[inline]
                #[target_feature(enable = $feat)]
                pub(super) unsafe fn digest_one(
                    &self,
                    kp: *const __m128i,
                    outer: &OuterPre,
                    lt_be: u32,
                ) -> [u8; 32] {
                    let v = _mm_cvtsi32_si128(lt_be.cast_signed());
                    let mut c0 = self.pre10_cd;
                    let mut a0 = _mm_sha256rnds2_epu32(
                        self.pre10_ab,
                        c0,
                        _mm_add_epi32(self.wk2_hi_base, _mm_slli_si128(v, 4)),
                    );
                    let m0 = _mm_add_epi32(self.c_m4, _mm_slli_si128(v, 8));
                    let m1 = _mm_sha256msg2_epu32(self.c_m5_pre, m0);
                    let m2 = sched(
                        _mm_or_si128(self.b0_m2, _mm_slli_si128(v, 12)),
                        self.b0_m3,
                        m0,
                        m1,
                    );
                    c0 = _mm_sha256rnds2_epu32(c0, a0, self.wk3);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, self.wk3_shuf);
                    let m3 = sched(self.b0_m3, m0, m1, m2);
                    let mut w = [m0, m1, m2, m3];
                    for q in 4..16usize {
                        let idx = q & 3;
                        quad(&mut a0, &mut c0, _mm_add_epi32(w[idx], kq(kp, q)));
                        if q < 12 {
                            w[idx] = sched(
                                w[idx],
                                w[(idx + 1) & 3],
                                w[(idx + 2) & 3],
                                w[(idx + 3) & 3],
                            );
                        }
                    }
                    let (o00, o01) = state_to_words(
                        _mm_add_epi32(a0, self.mid_ab),
                        _mm_add_epi32(c0, self.mid_cd),
                    );
                    let out = outer.hash_2x(kp, o00, o01, o00, o01);
                    state_to_bytes(out[0].0, out[0].1)
                }
            }

            /// Precomputed Dual-8 (`slot == 8, head_len == 1, kw.is_empty()`) state for `0x81` `nSequence`:
            /// skips rounds `0..1`, precomputes `wk1..wk3`, `wk*_shuf`, `m0_add`, `msg1_12`, and `msg1_23`.
            #[repr(C, align(16))]
            pub(super) struct Dual8Pre {
                mid_ab: __m128i,
                mid_cd: __m128i,
                pre2_ab: __m128i,
                pre2_cd: __m128i,
                wk0_hi_base: __m128i,
                b0_m0: __m128i,
                b0_m1: __m128i,
                b0_m3: __m128i,
                wk1: __m128i,
                wk1_shuf: __m128i,
                wk2: __m128i,
                wk2_shuf: __m128i,
                wk3: __m128i,
                wk3_shuf: __m128i,
                m0_add: __m128i,
                msg1_12: __m128i,
                msg1_23: __m128i,
            }

            impl Drop for Dual8Pre {
                fn drop(&mut self) {
                    // SAFETY: `Dual8Pre` is a plain-old-data `#[repr(C)]` struct of `__m128i` registers;
                    // volatile zero-fill prevents dead-store elimination of epoch SHA-256 midstate words.
                    unsafe {
                        std::ptr::write_volatile(self, std::mem::zeroed());
                    }
                    std::sync::atomic::compiler_fence(Ordering::SeqCst);
                }
            }

            impl Dual8Pre {
                #[inline]
                #[target_feature(enable = $feat)]
                pub(super) unsafe fn new(t: &X86EpochFast, kp: *const __m128i) -> Self {
                    let (mid_ab, mid_cd) = load_state(&t.mid);
                    let w = &t.head_words[0];
                    let p = w.as_ptr().cast::<__m128i>();
                    let m0 = _mm_loadu_si128(p);
                    let m1 = _mm_loadu_si128(p.add(1));
                    let m2 = _mm_loadu_si128(p.add(2));
                    let m3 = _mm_loadu_si128(p.add(3));
                    let pre2_cd = _mm_sha256rnds2_epu32(mid_cd, mid_ab, _mm_add_epi32(m0, kq(kp, 0)));
                    let wk0_hi_base = _mm_set_epi32(
                        0,
                        0,
                        w[3].wrapping_add(K256[3]).cast_signed(),
                        K256[2].cast_signed(),
                    );
                    let wk1 = _mm_add_epi32(m1, kq(kp, 1));
                    let wk2 = _mm_add_epi32(m2, kq(kp, 2));
                    let wk3 = _mm_add_epi32(m3, kq(kp, 3));
                    Self {
                        mid_ab,
                        mid_cd,
                        pre2_ab: mid_ab,
                        pre2_cd,
                        wk0_hi_base,
                        b0_m0: m0,
                        b0_m1: m1,
                        b0_m3: m3,
                        wk1,
                        wk1_shuf: _mm_shuffle_epi32(wk1, 0x0E),
                        wk2,
                        wk2_shuf: _mm_shuffle_epi32(wk2, 0x0E),
                        wk3,
                        wk3_shuf: _mm_shuffle_epi32(wk3, 0x0E),
                        m0_add: _mm_alignr_epi8(m3, m2, 4),
                        msg1_12: _mm_sha256msg1_epu32(m1, m2),
                        msg1_23: _mm_sha256msg1_epu32(m2, m3),
                    }
                }

                #[inline(never)]
                #[target_feature(enable = $feat)]
                pub(super) unsafe fn digest_top_2x(
                    &self,
                    kp: *const __m128i,
                    outer: &OuterPre,
                    s0_be: u32,
                    s1_be: u32,
                ) -> [u32; 2] {
                    let v0 = _mm_cvtsi32_si128(s0_be.cast_signed());
                    let v1 = _mm_cvtsi32_si128(s1_be.cast_signed());
                    let mut c0 = self.pre2_cd;
                    let mut c1 = self.pre2_cd;
                    let mut a0 =
                        _mm_sha256rnds2_epu32(self.pre2_ab, c0, _mm_add_epi32(self.wk0_hi_base, v0));
                    let mut a1 =
                        _mm_sha256rnds2_epu32(self.pre2_ab, c1, _mm_add_epi32(self.wk0_hi_base, v1));
                    let mut m00 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(
                            _mm_sha256msg1_epu32(
                                _mm_or_si128(self.b0_m0, _mm_slli_si128(v0, 8)),
                                self.b0_m1,
                            ),
                            self.m0_add,
                        ),
                        self.b0_m3,
                    );
                    let mut m10 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(
                            _mm_sha256msg1_epu32(
                                _mm_or_si128(self.b0_m0, _mm_slli_si128(v1, 8)),
                                self.b0_m1,
                            ),
                            self.m0_add,
                        ),
                        self.b0_m3,
                    );
                    c0 = _mm_sha256rnds2_epu32(c0, a0, self.wk1);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, self.wk1);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, self.wk1_shuf);
                    a1 = _mm_sha256rnds2_epu32(a1, c1, self.wk1_shuf);
                    let mut m01 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(self.msg1_12, _mm_alignr_epi8(m00, self.b0_m3, 4)),
                        m00,
                    );
                    let mut m11 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(self.msg1_12, _mm_alignr_epi8(m10, self.b0_m3, 4)),
                        m10,
                    );
                    c0 = _mm_sha256rnds2_epu32(c0, a0, self.wk2);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, self.wk2);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, self.wk2_shuf);
                    a1 = _mm_sha256rnds2_epu32(a1, c1, self.wk2_shuf);
                    let mut m02 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(self.msg1_23, _mm_alignr_epi8(m01, m00, 4)),
                        m01,
                    );
                    let mut m12 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(self.msg1_23, _mm_alignr_epi8(m11, m10, 4)),
                        m11,
                    );
                    c0 = _mm_sha256rnds2_epu32(c0, a0, self.wk3);
                    c1 = _mm_sha256rnds2_epu32(c1, a1, self.wk3);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, self.wk3_shuf);
                    a1 = _mm_sha256rnds2_epu32(a1, c1, self.wk3_shuf);
                    let mut m03 = sched(self.b0_m3, m00, m01, m02);
                    let mut m13 = sched(self.b0_m3, m10, m11, m12);
                    tail_quads_2x!(
                        kp,
                        kq(kp, 15),
                        a0,
                        c0,
                        m00,
                        m01,
                        m02,
                        m03,
                        a1,
                        c1,
                        m10,
                        m11,
                        m12,
                        m13
                    );
                    let (o00, o01) = state_to_words(
                        _mm_add_epi32(a0, self.mid_ab),
                        _mm_add_epi32(c0, self.mid_cd),
                    );
                    let (o10, o11) = state_to_words(
                        _mm_add_epi32(a1, self.mid_ab),
                        _mm_add_epi32(c1, self.mid_cd),
                    );
                    outer_top_2x!(outer, kp, o00, o01, o10, o11)
                }

                #[inline]
                #[target_feature(enable = $feat)]
                pub(super) unsafe fn digest_one(
                    &self,
                    kp: *const __m128i,
                    outer: &OuterPre,
                    s_be: u32,
                ) -> [u8; 32] {
                    let v = _mm_cvtsi32_si128(s_be.cast_signed());
                    let mut c0 = self.pre2_cd;
                    let mut a0 =
                        _mm_sha256rnds2_epu32(self.pre2_ab, c0, _mm_add_epi32(self.wk0_hi_base, v));
                    let m0 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(
                            _mm_sha256msg1_epu32(
                                _mm_or_si128(self.b0_m0, _mm_slli_si128(v, 8)),
                                self.b0_m1,
                            ),
                            self.m0_add,
                        ),
                        self.b0_m3,
                    );
                    c0 = _mm_sha256rnds2_epu32(c0, a0, self.wk1);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, self.wk1_shuf);
                    let m1 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(self.msg1_12, _mm_alignr_epi8(m0, self.b0_m3, 4)),
                        m0,
                    );
                    c0 = _mm_sha256rnds2_epu32(c0, a0, self.wk2);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, self.wk2_shuf);
                    let m2 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(self.msg1_23, _mm_alignr_epi8(m1, m0, 4)),
                        m1,
                    );
                    c0 = _mm_sha256rnds2_epu32(c0, a0, self.wk3);
                    a0 = _mm_sha256rnds2_epu32(a0, c0, self.wk3_shuf);
                    let m3 = sched(self.b0_m3, m0, m1, m2);
                    let mut w = [m0, m1, m2, m3];
                    for q in 4..16usize {
                        let idx = q & 3;
                        quad(&mut a0, &mut c0, _mm_add_epi32(w[idx], kq(kp, q)));
                        if q < 12 {
                            w[idx] = sched(
                                w[idx],
                                w[(idx + 1) & 3],
                                w[(idx + 2) & 3],
                                w[(idx + 3) & 3],
                            );
                        }
                    }
                    let (o00, o01) = state_to_words(
                        _mm_add_epi32(a0, self.mid_ab),
                        _mm_add_epi32(c0, self.mid_cd),
                    );
                    let out = outer.hash_2x(kp, o00, o01, o00, o01);
                    state_to_bytes(out[0].0, out[0].1)
                }
            }

            /// Specialized single-lane top-32 evaluator for secondary gate `D_8`
            /// (`slot == 6, q == 1, r == 2, head_len == 1, kw.is_empty()`).
            #[repr(C, align(16))]
            pub(super) struct Gate6Pre {
                mid_ab: __m128i,
                mid_cd: __m128i,
                b0_m0: __m128i,
                b0_m1: __m128i,
                b0_m3: __m128i,
                wk1: __m128i,
                wk1_shuf: __m128i,
                wk2: __m128i,
                wk2_shuf: __m128i,
                wk3: __m128i,
                wk3_shuf: __m128i,
                m0_add: __m128i,
                msg1_12: __m128i,
                msg1_23: __m128i,
            }

            impl Drop for Gate6Pre {
                fn drop(&mut self) {
                    // SAFETY: `Gate6Pre` is a plain-old-data `#[repr(C)]` struct of `__m128i` registers;
                    // volatile zero-fill prevents dead-store elimination of epoch SHA-256 midstate words.
                    unsafe {
                        std::ptr::write_volatile(self, std::mem::zeroed());
                    }
                    std::sync::atomic::compiler_fence(Ordering::SeqCst);
                }
            }

            impl Gate6Pre {
                #[inline]
                #[target_feature(enable = $feat)]
                pub(super) unsafe fn new(t: &X86EpochFast, kp: *const __m128i) -> Self {
                    let (mid_ab, mid_cd) = load_state(&t.mid);
                    let p = t.head_words[0].as_ptr().cast::<__m128i>();
                    let m0 = _mm_loadu_si128(p);
                    let m1 = _mm_loadu_si128(p.add(1));
                    let m2 = _mm_loadu_si128(p.add(2));
                    let m3 = _mm_loadu_si128(p.add(3));
                    let wk1 = _mm_add_epi32(m1, kq(kp, 1));
                    let wk2 = _mm_add_epi32(m2, kq(kp, 2));
                    let wk3 = _mm_add_epi32(m3, kq(kp, 3));
                    Self {
                        mid_ab,
                        mid_cd,
                        b0_m0: m0,
                        b0_m1: m1,
                        b0_m3: m3,
                        wk1,
                        wk1_shuf: _mm_shuffle_epi32(wk1, 0x0E),
                        wk2,
                        wk2_shuf: _mm_shuffle_epi32(wk2, 0x0E),
                        wk3,
                        wk3_shuf: _mm_shuffle_epi32(wk3, 0x0E),
                        m0_add: _mm_alignr_epi8(m3, m2, 4),
                        msg1_12: _mm_sha256msg1_epu32(m1, m2),
                        msg1_23: _mm_sha256msg1_epu32(m2, m3),
                    }
                }

                #[cold]
                #[inline(never)]
                #[target_feature(enable = $feat)]
                pub(super) unsafe fn top_1x(
                    &self,
                    kp: *const __m128i,
                    outer: &OuterPre,
                    lt_be: u32,
                ) -> u32 {
                    let sp = _mm_set_epi32(
                        0,
                        (lt_be << 16).cast_signed(),
                        (lt_be >> 16).cast_signed(),
                        0,
                    );
                    let m0 = _mm_or_si128(self.b0_m0, sp);
                    let wk0 = _mm_add_epi32(m0, kq(kp, 0));
                    let mut c = _mm_sha256rnds2_epu32(self.mid_cd, self.mid_ab, wk0);
                    let mut a =
                        _mm_sha256rnds2_epu32(self.mid_ab, c, _mm_shuffle_epi32(wk0, 0x0E));
                    let w0 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(_mm_sha256msg1_epu32(m0, self.b0_m1), self.m0_add),
                        self.b0_m3,
                    );
                    c = _mm_sha256rnds2_epu32(c, a, self.wk1);
                    a = _mm_sha256rnds2_epu32(a, c, self.wk1_shuf);
                    let w1 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(self.msg1_12, _mm_alignr_epi8(w0, self.b0_m3, 4)),
                        w0,
                    );
                    c = _mm_sha256rnds2_epu32(c, a, self.wk2);
                    a = _mm_sha256rnds2_epu32(a, c, self.wk2_shuf);
                    let w2 = _mm_sha256msg2_epu32(
                        _mm_add_epi32(self.msg1_23, _mm_alignr_epi8(w1, w0, 4)),
                        w1,
                    );
                    c = _mm_sha256rnds2_epu32(c, a, self.wk3);
                    a = _mm_sha256rnds2_epu32(a, c, self.wk3_shuf);
                    let w3 = sched(self.b0_m3, w0, w1, w2);
                    let mut w = [w0, w1, w2, w3];
                    for q in 4..16usize {
                        let idx = q & 3;
                        quad(&mut a, &mut c, _mm_add_epi32(w[idx], kq(kp, q)));
                        if q < 12 {
                            w[idx] = sched(
                                w[idx],
                                w[(idx + 1) & 3],
                                w[(idx + 2) & 3],
                                w[(idx + 3) & 3],
                            );
                        }
                    }
                    let (o0, o1) = state_to_words(
                        _mm_add_epi32(a, self.mid_ab),
                        _mm_add_epi32(c, self.mid_cd),
                    );
                    outer.hash_top_1x(kp, o0, o1)
                }
            }

            pub(super) struct TplPre<'a> {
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

            impl Drop for TplPre<'_> {
                fn drop(&mut self) {
                    // SAFETY: zeroing only plain-old-data `__m128i` fields (never the `kw` slice reference).
                    unsafe {
                        let z: __m128i = std::mem::zeroed();
                        std::ptr::write_volatile(&raw mut self.mid_ab, z);
                        std::ptr::write_volatile(&raw mut self.mid_cd, z);
                        std::ptr::write_volatile(&raw mut self.pre_ab, z);
                        std::ptr::write_volatile(&raw mut self.pre_cd, z);
                        std::ptr::write_volatile(&raw mut self.b0, [z; 4]);
                        std::ptr::write_volatile(&raw mut self.b1, [z; 4]);
                        std::ptr::write_volatile(&raw mut self.msg1_01, z);
                        std::ptr::write_volatile(&raw mut self.msg1_12, z);
                        std::ptr::write_volatile(&raw mut self.b1_wk1, z);
                        std::ptr::write_volatile(&raw mut self.b1_wk2, z);
                        std::ptr::write_volatile(&raw mut self.b1_wk3, z);
                        std::ptr::write_volatile(&raw mut self.b1_msg1_12, z);
                        std::ptr::write_volatile(&raw mut self.b1_msg1_23, z);
                    }
                    std::sync::atomic::compiler_fence(Ordering::SeqCst);
                }
            }

            impl<'a> TplPre<'a> {
                #[inline]
                #[target_feature(enable = $feat)]
                pub(super) unsafe fn new(t: &'a X86EpochFast, kp: *const __m128i) -> Self {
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

                #[inline]
                #[target_feature(enable = $feat)]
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
                        m[qi + 1] =
                            _mm_or_si128(m[qi + 1], _mm_set_epi32(0, 0, 0, sv1.cast_signed()));
                    }
                    (m, if q == 15 { sv1 } else { 0 })
                }

                #[inline]
                #[allow(
                    clippy::too_many_lines,
                    reason = "4-way skip_quads dispatch keeps block-0 SHA-NI schedule fully unrolled"
                )]
                #[target_feature(enable = $feat)]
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
                    tail_quads_2x!(
                        kp,
                        kq(kp, 15),
                        a0,
                        c0,
                        m00,
                        m01,
                        m02,
                        m03,
                        a1,
                        c1,
                        m10,
                        m11,
                        m12,
                        m13
                    );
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
                #[target_feature(enable = $feat)]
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
                    let mut m00 =
                        _mm_or_si128(self.b1[0], _mm_set_epi32(0, 0, 0, sv0.cast_signed()));
                    let mut m10 =
                        _mm_or_si128(self.b1[0], _mm_set_epi32(0, 0, 0, sv1.cast_signed()));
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
                    tail_quads_2x!(
                        kp,
                        kq(kp, 15),
                        a0,
                        c0,
                        m00,
                        m01,
                        m02,
                        m03,
                        a1,
                        c1,
                        m10,
                        m11,
                        m12,
                        m13
                    );
                    [
                        (_mm_add_epi32(a0, a0_0), _mm_add_epi32(c0, c0_0)),
                        (_mm_add_epi32(a1, a1_0), _mm_add_epi32(c1, c1_0)),
                    ]
                }

                #[inline]
                #[target_feature(enable = $feat)]
                pub(super) unsafe fn digest_2x(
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

                #[cold]
                #[inline(never)]
                #[target_feature(enable = $feat)]
                unsafe fn top_1x(&self, kp: *const __m128i, outer: &OuterPre, lt_be: u32) -> u32 {
                    let out = self.digest_2x(kp, outer, lt_be, lt_be);
                    _mm_extract_epi32(out[0].0, 3).cast_unsigned()
                }
            }

            #[inline]
            #[target_feature(enable = $feat)]
            unsafe fn compress_kw_2x(
                st: [(__m128i, __m128i); 2],
                kw: &Kw,
            ) -> [(__m128i, __m128i); 2] {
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

            enum SecGatePre<'a> {
                Gate6(Gate6Pre),
                Generic(TplPre<'a>),
            }

            impl<'a> SecGatePre<'a> {
                #[inline]
                #[target_feature(enable = $feat)]
                unsafe fn new(t: &'a X86EpochFast, kp: *const __m128i) -> Self {
                    if t.is_gate6() {
                        Self::Gate6(Gate6Pre::new(t, kp))
                    } else {
                        Self::Generic(TplPre::new(t, kp))
                    }
                }

                #[inline]
                #[target_feature(enable = $feat)]
                unsafe fn top_1x(&self, kp: *const __m128i, outer: &OuterPre, val_be: u32) -> u32 {
                    match self {
                        Self::Gate6(g) => g.top_1x(kp, outer, val_be),
                        Self::Generic(tp) => tp.top_1x(kp, outer, val_be),
                    }
                }
            }

            #[target_feature(enable = $feat)]
            pub(super) unsafe fn digest_one(t: &X86EpochFast, val_le: [u8; 4]) -> [u8; 32] {
                let kp = K256_ALIGNED.0.as_ptr().cast::<__m128i>();
                let outer = OuterPre::new(kp);
                let be = u32::from_be_bytes(val_le);
                if t.is_dual52() {
                    let dp = Dual52Pre::new(t, kp);
                    return dp.digest_one(kp, &outer, be);
                }
                if t.is_dual8() {
                    let d8 = Dual8Pre::new(t, kp);
                    return d8.digest_one(kp, &outer, be);
                }
                let tp = TplPre::new(t, kp);
                let out = tp.digest_2x(kp, &outer, be, be);
                state_to_bytes(out[0].0, out[0].1)
            }

            #[target_feature(enable = $feat)]
            pub(super) unsafe fn scan_pair_4byte<F>(
                d_tight: &X86EpochFast,
                d_hub: &X86EpochFast,
                filter: &Filter,
                stage2: Option<(&Stage2, u32)>,
                sec_gate: Option<(&X86EpochFast, u32)>,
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
                    return scan_pair_dual52(
                        d_tight, d_hub, filter, stage2, sec_gate, xor_mask, or_mask, a, b, best_k,
                        on_hit,
                    );
                }
                if d_tight.is_dual8() && d_hub.is_dual8() {
                    return scan_pair_dual8(
                        d_tight, d_hub, filter, stage2, sec_gate, xor_mask, or_mask, a, b, best_k,
                        on_hit,
                    );
                }
                scan_pair_generic(
                    d_tight, d_hub, filter, stage2, sec_gate, xor_mask, or_mask, a, b, best_k,
                    on_hit,
                )
            }

            #[cold]
            #[inline(never)]
            #[target_feature(enable = $feat)]
            unsafe fn verify_dual52_hit<F>(
                kp: *const __m128i,
                outer: &OuterPre,
                dtp: &Dual52Pre,
                dhp: &Dual52Pre,
                stage2: Option<(&Stage2, u32)>,
                sec_pre: Option<(&SecGatePre<'_>, u32)>,
                k: u64,
                v_u32: u32,
                tight_top: u32,
                hub_top: u32,
                on_hit: &mut F,
            ) -> bool
            where
                F: FnMut(u64, [u8; 4], [u8; 32], [u8; 32]) -> bool,
            {
                let v_be = v_u32.swap_bytes();
                if let Some((s2, rad0)) = stage2 {
                    if !s2.pass(rad0, hub_top, tight_top) {
                        return false;
                    }
                    if let Some((sp, rad1)) = sec_pre {
                        let sec_top = sp.top_1x(kp, outer, v_be);
                        if !s2.pass(rad1, hub_top, sec_top) {
                            return false;
                        }
                    }
                }
                let ztb = dtp.digest_one(kp, outer, v_be);
                let zhb = dhp.digest_one(kp, outer, v_be);
                on_hit(k, v_u32.to_le_bytes(), ztb, zhb)
            }

            #[inline(never)]
            #[target_feature(enable = $feat)]
            unsafe fn scan_pair_dual52<F>(
                d_tight: &X86EpochFast,
                d_hub: &X86EpochFast,
                filter: &Filter,
                stage2: Option<(&Stage2, u32)>,
                sec_gate: Option<(&X86EpochFast, u32)>,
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
                let kp = K256_ALIGNED.0.as_ptr().cast::<__m128i>();
                let outer = OuterPre::new(kp);
                let dtp = Dual52Pre::new(d_tight, kp);
                let dhp = Dual52Pre::new(d_hub, kp);
                let sec_pre = sec_gate.map(|(ds, rad1)| (SecGatePre::new(ds, kp), rad1));
                let sec_ref = sec_pre.as_ref().map(|(sp, rad1)| (sp, *rad1));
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
                    let zt = dtp.digest_top_2x(kp, &outer, v0.swap_bytes(), v1.swap_bytes());
                    let zh = dhp.digest_top_2x(kp, &outer, v0.swap_bytes(), v1.swap_bytes());
                    scanned += if k1 < b { 2 } else { 1 };
                    if filter.pass_top32(zh[0], zt[0])
                        && verify_dual52_hit(
                            kp, &outer, &dtp, &dhp, stage2, sec_ref, k0, v0, zt[0], zh[0],
                            &mut on_hit,
                        )
                    {
                        return scanned;
                    }
                    if k1 < b
                        && filter.pass_top32(zh[1], zt[1])
                        && verify_dual52_hit(
                            kp, &outer, &dtp, &dhp, stage2, sec_ref, k1, v1, zt[1], zh[1],
                            &mut on_hit,
                        )
                    {
                        return scanned;
                    }
                    k = k.saturating_add(2);
                }
                scanned
            }

            #[cold]
            #[inline(never)]
            #[target_feature(enable = $feat)]
            unsafe fn verify_dual8_hit<F>(
                kp: *const __m128i,
                outer: &OuterPre,
                dtp: &Dual8Pre,
                dhp: &Dual8Pre,
                stage2: Option<(&Stage2, u32)>,
                sec_pre: Option<(&SecGatePre<'_>, u32)>,
                k: u64,
                v_u32: u32,
                tight_top: u32,
                hub_top: u32,
                on_hit: &mut F,
            ) -> bool
            where
                F: FnMut(u64, [u8; 4], [u8; 32], [u8; 32]) -> bool,
            {
                let v_be = v_u32.swap_bytes();
                if let Some((s2, rad0)) = stage2 {
                    if !s2.pass(rad0, hub_top, tight_top) {
                        return false;
                    }
                    if let Some((sp, rad1)) = sec_pre {
                        let sec_top = sp.top_1x(kp, outer, v_be);
                        if !s2.pass(rad1, hub_top, sec_top) {
                            return false;
                        }
                    }
                }
                let ztb = dtp.digest_one(kp, outer, v_be);
                let zhb = dhp.digest_one(kp, outer, v_be);
                on_hit(k, v_u32.to_le_bytes(), ztb, zhb)
            }

            #[inline(never)]
            #[target_feature(enable = $feat)]
            unsafe fn scan_pair_dual8<F>(
                d_tight: &X86EpochFast,
                d_hub: &X86EpochFast,
                filter: &Filter,
                stage2: Option<(&Stage2, u32)>,
                sec_gate: Option<(&X86EpochFast, u32)>,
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
                let kp = K256_ALIGNED.0.as_ptr().cast::<__m128i>();
                let outer = OuterPre::new(kp);
                let dtp = Dual8Pre::new(d_tight, kp);
                let dhp = Dual8Pre::new(d_hub, kp);
                let sec_pre = sec_gate.map(|(ds, rad1)| (SecGatePre::new(ds, kp), rad1));
                let sec_ref = sec_pre.as_ref().map(|(sp, rad1)| (sp, *rad1));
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
                    let zt = dtp.digest_top_2x(kp, &outer, v0.swap_bytes(), v1.swap_bytes());
                    let zh = dhp.digest_top_2x(kp, &outer, v0.swap_bytes(), v1.swap_bytes());
                    scanned += if k1 < b { 2 } else { 1 };
                    if filter.pass_top32(zh[0], zt[0])
                        && verify_dual8_hit(
                            kp, &outer, &dtp, &dhp, stage2, sec_ref, k0, v0, zt[0], zh[0],
                            &mut on_hit,
                        )
                    {
                        return scanned;
                    }
                    if k1 < b
                        && filter.pass_top32(zh[1], zt[1])
                        && verify_dual8_hit(
                            kp, &outer, &dtp, &dhp, stage2, sec_ref, k1, v1, zt[1], zh[1],
                            &mut on_hit,
                        )
                    {
                        return scanned;
                    }
                    k = k.saturating_add(2);
                }
                scanned
            }

            #[inline(never)]
            #[target_feature(enable = $feat)]
            unsafe fn scan_pair_generic<F>(
                d_tight: &X86EpochFast,
                d_hub: &X86EpochFast,
                filter: &Filter,
                stage2: Option<(&Stage2, u32)>,
                sec_gate: Option<(&X86EpochFast, u32)>,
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
                let kp = K256_ALIGNED.0.as_ptr().cast::<__m128i>();
                let outer = OuterPre::new(kp);
                let dtp = TplPre::new(d_tight, kp);
                let dhp = TplPre::new(d_hub, kp);
                let sec_pre = sec_gate.map(|(ds, rad1)| (SecGatePre::new(ds, kp), rad1));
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
                    let le0 =
                        ((u32::try_from(k0).unwrap_or(u32::MAX) ^ xor_mask) | or_mask).to_le_bytes();
                    let le1 =
                        ((u32::try_from(k1).unwrap_or(u32::MAX) ^ xor_mask) | or_mask).to_le_bytes();
                    let be0 = u32::from_be_bytes(le0);
                    let be1 = u32::from_be_bytes(le1);
                    let zt = dtp.digest_2x(kp, &outer, be0, be1);
                    let zh = dhp.digest_2x(kp, &outer, be0, be1);
                    scanned += if k1 < b { 2 } else { 1 };
                    for (l, (kl, lel, bel)) in
                        [(k0, le0, be0), (k1, le1, be1)].into_iter().enumerate()
                    {
                        if kl >= b {
                            break;
                        }
                        let hub_top = _mm_extract_epi32(zh[l].0, 3).cast_unsigned();
                        let tight_top = _mm_extract_epi32(zt[l].0, 3).cast_unsigned();
                        if filter.pass_top32(hub_top, tight_top) {
                            if let Some((s2, rad0)) = stage2 {
                                if !s2.pass(rad0, hub_top, tight_top) {
                                    continue;
                                }
                                if let Some((ref sp, rad1)) = sec_pre {
                                    if !s2.pass(rad1, hub_top, sp.top_1x(kp, &outer, bel)) {
                                        continue;
                                    }
                                }
                            }
                            let ztb = state_to_bytes(zt[l].0, zt[l].1);
                            let zhb = state_to_bytes(zh[l].0, zh[l].1);
                            if on_hit(kl, lel, ztb, zhb) {
                                return scanned;
                            }
                        }
                    }
                    k = k.saturating_add(2);
                }
                scanned
            }

            #[cold]
            #[inline(never)]
            #[target_feature(enable = $feat)]
            unsafe fn check_dual52_cold(
                ctx: &EpochColdCtx<'_>,
                kp: *const __m128i,
                outer: &OuterPre,
                sec_pre: Option<&SecGatePre<'_>>,
                k: u64,
                z1_top: u32,
                z0_top: u32,
                out: &mut Vec<Hit>,
            ) {
                let lt_u32 = u32::try_from(k).unwrap_or(u32::MAX) ^ ctx.e.mask;
                let lt = lt_u32.to_le_bytes();
                if let Some(s2) = ctx.stage2 {
                    if !s2.pass(ctx.rad0, z0_top, z1_top) {
                        return;
                    }
                    if let Some((i1, rad1)) = ctx.sec_gate {
                        let z_sec_top = if let Some(sp) = sec_pre {
                            sp.top_1x(kp, outer, lt_u32.swap_bytes())
                        } else if let Some(ef) = ctx.digests.get(i1) {
                            ef.digest_top32(lt)
                        } else {
                            return;
                        };
                        if !s2.pass(rad1, z0_top, z_sec_top) {
                            return;
                        }
                    }
                }
                let (Some(d1), Some(d0)) = (ctx.digests.get(ctx.i0), ctx.digests.get(ctx.z0_idx))
                else {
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
            #[target_feature(enable = $feat)]
            unsafe fn check_epoch_cold(
                ctx: &EpochColdCtx<'_>,
                kp: *const __m128i,
                outer: &OuterPre,
                sec_pre: Option<&SecGatePre<'_>>,
                k: u64,
                lt: [u8; 4],
                z1: (__m128i, __m128i),
                z0: (__m128i, __m128i),
                out: &mut Vec<Hit>,
            ) {
                if let Some(s2) = ctx.stage2 {
                    let z0_top = _mm_extract_epi32(z0.0, 3).cast_unsigned();
                    let z1_top = _mm_extract_epi32(z1.0, 3).cast_unsigned();
                    if !s2.pass(ctx.rad0, z0_top, z1_top) {
                        return;
                    }
                    if let Some((i1, rad1)) = ctx.sec_gate {
                        let z_sec_top = if let Some(sp) = sec_pre {
                            sp.top_1x(kp, outer, u32::from_be_bytes(lt))
                        } else if let Some(ef) = ctx.digests.get(i1) {
                            ef.digest_top32(lt)
                        } else {
                            return;
                        };
                        if !s2.pass(rad1, z0_top, z_sec_top) {
                            return;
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

            #[target_feature(enable = $feat)]
            pub(super) unsafe fn epoch(
                ctx: &EpochColdCtx<'_>,
                d1: &X86EpochFast,
                d0: &X86EpochFast,
                d_sec: Option<&X86EpochFast>,
                first_filter: &Filter,
                a: u64,
                b: u64,
                out: &mut Vec<Hit>,
            ) {
                if d1.is_dual52() && d0.is_dual52() {
                    epoch_dual52(ctx, d1, d0, d_sec, first_filter, a, b, out);
                } else {
                    epoch_generic(ctx, d1, d0, d_sec, first_filter, a, b, out);
                }
            }

            #[inline(never)]
            #[target_feature(enable = $feat)]
            unsafe fn epoch_dual52(
                ctx: &EpochColdCtx<'_>,
                d1: &X86EpochFast,
                d0: &X86EpochFast,
                d_sec: Option<&X86EpochFast>,
                first_filter: &Filter,
                a: u64,
                b: u64,
                out: &mut Vec<Hit>,
            ) {
                let kp = K256_ALIGNED.0.as_ptr().cast::<__m128i>();
                let outer = OuterPre::new(kp);
                let d1p = Dual52Pre::new(d1, kp);
                let d0p = Dual52Pre::new(d0, kp);
                let sec_pre = d_sec.map(|ds| SecGatePre::new(ds, kp));
                let mask = ctx.e.mask;
                let b = b.min(crate::spend::EPOCH_TRIES);
                let mut k = a;
                while k < b {
                    let k0 = k;
                    let k1 = k.saturating_add(1);
                    let lt0_be = (u32::try_from(k0).unwrap_or(u32::MAX) ^ mask).swap_bytes();
                    let lt1_be = (u32::try_from(k1).unwrap_or(u32::MAX) ^ mask).swap_bytes();
                    let z1 = d1p.digest_top_2x(kp, &outer, lt0_be, lt1_be);
                    let z0 = d0p.digest_top_2x(kp, &outer, lt0_be, lt1_be);
                    if first_filter.pass_top32(z0[0], z1[0]) {
                        check_dual52_cold(ctx, kp, &outer, sec_pre.as_ref(), k0, z1[0], z0[0], out);
                    }
                    if k1 < b && first_filter.pass_top32(z0[1], z1[1]) {
                        check_dual52_cold(ctx, kp, &outer, sec_pre.as_ref(), k1, z1[1], z0[1], out);
                    }
                    k = k.saturating_add(2);
                }
            }

            #[inline(never)]
            #[target_feature(enable = $feat)]
            unsafe fn epoch_generic(
                ctx: &EpochColdCtx<'_>,
                d1: &X86EpochFast,
                d0: &X86EpochFast,
                d_sec: Option<&X86EpochFast>,
                first_filter: &Filter,
                a: u64,
                b: u64,
                out: &mut Vec<Hit>,
            ) {
                let kp = K256_ALIGNED.0.as_ptr().cast::<__m128i>();
                let outer = OuterPre::new(kp);
                let d1p = TplPre::new(d1, kp);
                let d0p = TplPre::new(d0, kp);
                let sec_pre = d_sec.map(|ds| SecGatePre::new(ds, kp));
                let mask = ctx.e.mask;
                let b = b.min(crate::spend::EPOCH_TRIES);
                let mut k = a;
                while k < b {
                    let k0 = k;
                    let k1 = k.saturating_add(1);
                    let lt0_le = (u32::try_from(k0).unwrap_or(u32::MAX) ^ mask).to_le_bytes();
                    let lt1_le = (u32::try_from(k1).unwrap_or(u32::MAX) ^ mask).to_le_bytes();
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
                        check_epoch_cold(
                            ctx,
                            kp,
                            &outer,
                            sec_pre.as_ref(),
                            k0,
                            lt0_le,
                            z1[0],
                            z0[0],
                            out,
                        );
                    }
                    if k1 < b
                        && first_filter.pass_top32(
                            _mm_extract_epi32(z0[1].0, 3).cast_unsigned(),
                            _mm_extract_epi32(z1[1].0, 3).cast_unsigned(),
                        )
                    {
                        check_epoch_cold(
                            ctx,
                            kp,
                            &outer,
                            sec_pre.as_ref(),
                            k1,
                            lt1_le,
                            z1[1],
                            z0[1],
                            out,
                        );
                    }
                    k = k.saturating_add(2);
                }
            }
        }
    };
}

define_shani_kernels!(vex, "sha,avx,avx2");
define_shani_kernels!(sse, "sha,sse2,ssse3,sse4.1");

#[cfg(test)]
mod tests {
    use super::{has_avx2, sse, vex, X86EpochFast, K256_ALIGNED};
    use crate::job::Template;
    use crate::sha256;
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
        let lt0_le = 0x1234_5678u32.to_le_bytes();
        let lt1_le = 0x9abc_def0u32.to_le_bytes();
        let be0 = u32::from_be_bytes(lt0_le);
        let be1 = u32::from_be_bytes(lt1_le);

        for rem in 0..64usize {
            let len = 128 + rem;
            let mut pre: Vec<u8> = (0..len)
                .map(|i| u8::try_from(i & 0xff).unwrap().wrapping_mul(19) ^ 0x3c)
                .collect();
            pre[len - 32..].copy_from_slice(&value);
            let tpl = Template::new(&pre, len - 32).unwrap();
            let xf = X86EpochFast::new(&tpl, &value).unwrap();
            let xf4 = X86EpochFast::from_preimage_4byte(&pre, len - 8).unwrap();

            assert_eq!(xf.is_dual52(), rem == 52, "Dual-52 must trigger at rem=52");
            assert_eq!(
                xf4.is_dual8(),
                rem == 16,
                "Dual-8 must trigger at slot=8 (rem=16)"
            );
            assert_eq!(
                xf4.is_gate6(),
                rem == 14,
                "Gate-6 must trigger at slot=6 (rem=14)"
            );

            // SAFETY: backend() confirmed ShaNi.
            unsafe {
                let kp = K256_ALIGNED.0.as_ptr().cast::<__m128i>();
                let want = [
                    {
                        let mut v = value;
                        v[24..28].copy_from_slice(&lt0_le);
                        tpl.digest(&v)
                    },
                    {
                        let mut v = value;
                        v[24..28].copy_from_slice(&lt1_le);
                        tpl.digest(&v)
                    },
                ];
                let want_top = want.map(|w| u32::from_be_bytes([w[0], w[1], w[2], w[3]]));

                // Exercise SSE fallback explicitly on every alignment.
                let sse_outer = sse::OuterPre::new(kp);
                let sse_tp = sse::TplPre::new(&xf, kp);
                let sse_out = sse_tp.digest_2x(kp, &sse_outer, be0, be1);
                assert_eq!(
                    [
                        sse::state_to_bytes(sse_out[0].0, sse_out[0].1),
                        sse::state_to_bytes(sse_out[1].0, sse_out[1].1),
                    ],
                    want,
                    "SSE TplPre rem={rem}"
                );
                assert_eq!(
                    [sse::digest_one(&xf4, lt0_le), sse::digest_one(&xf4, lt1_le)],
                    want,
                    "SSE digest_one rem={rem}"
                );
                if xf.is_dual52() {
                    let dp = sse::Dual52Pre::new(&xf, kp);
                    assert_eq!(dp.digest_top_2x(kp, &sse_outer, be0, be1), want_top);
                    assert_eq!(
                        [
                            dp.digest_one(kp, &sse_outer, be0),
                            dp.digest_one(kp, &sse_outer, be1),
                        ],
                        want
                    );
                }
                if xf4.is_dual8() {
                    let d8 = sse::Dual8Pre::new(&xf4, kp);
                    assert_eq!(d8.digest_top_2x(kp, &sse_outer, be0, be1), want_top);
                    assert_eq!(
                        [
                            d8.digest_one(kp, &sse_outer, be0),
                            d8.digest_one(kp, &sse_outer, be1),
                        ],
                        want
                    );
                }
                if xf4.is_gate6() {
                    let g6 = sse::Gate6Pre::new(&xf4, kp);
                    assert_eq!(
                        [
                            g6.top_1x(kp, &sse_outer, be0),
                            g6.top_1x(kp, &sse_outer, be1),
                        ],
                        want_top
                    );
                }

                // Exercise VEX 3-operand path when AVX2 is available.
                if has_avx2() {
                    let vex_outer = vex::OuterPre::new(kp);
                    let vex_tp = vex::TplPre::new(&xf, kp);
                    let vex_out = vex_tp.digest_2x(kp, &vex_outer, be0, be1);
                    assert_eq!(
                        [
                            vex::state_to_bytes(vex_out[0].0, vex_out[0].1),
                            vex::state_to_bytes(vex_out[1].0, vex_out[1].1),
                        ],
                        want,
                        "VEX TplPre rem={rem}"
                    );
                    assert_eq!(
                        [xf4.digest_one(lt0_le), xf4.digest_one(lt1_le)],
                        want,
                        "VEX digest_one rem={rem}"
                    );
                    if xf.is_dual52() {
                        let dp = vex::Dual52Pre::new(&xf, kp);
                        assert_eq!(dp.digest_top_2x(kp, &vex_outer, be0, be1), want_top);
                        assert_eq!(
                            [
                                dp.digest_one(kp, &vex_outer, be0),
                                dp.digest_one(kp, &vex_outer, be1),
                            ],
                            want
                        );
                    }
                    if xf4.is_dual8() {
                        let d8 = vex::Dual8Pre::new(&xf4, kp);
                        assert_eq!(d8.digest_top_2x(kp, &vex_outer, be0, be1), want_top);
                        assert_eq!(
                            [
                                d8.digest_one(kp, &vex_outer, be0),
                                d8.digest_one(kp, &vex_outer, be1),
                            ],
                            want
                        );
                    }
                    if xf4.is_gate6() {
                        let g6 = vex::Gate6Pre::new(&xf4, kp);
                        assert_eq!(
                            [
                                g6.top_1x(kp, &vex_outer, be0),
                                g6.top_1x(kp, &vex_outer, be1),
                            ],
                            want_top
                        );
                    }
                }
            }
        }
    }
}
