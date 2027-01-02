//! Unified pure-SHA-256 (`0` RIPEMD-160 / `0` SHA-1) `N = 91, g = 4, H = 9, m = 5` PQSB
//! engine for `tags-79-h256-turbo` (`W1a`), `tags-85-h256` (`W2-Opt9`), and `tags-87-h256` (`W1a`).
//!
//! All three locks share the same single-bank `OP_HASH256` 32-byte opening + `OP_SHA256` 32-byte
//! tag architecture, the same 52-item witness stack (`53` wire items including `witnessScript`),
//! exact `3,345 B <= 3,600 B` script size (`289 B` constant body + `18 B` trailing pad), exact
//! `201 / 201` consensus ops, zero `[64..=73]` DER dead-zone hits, and exact Dual-52 alignment
//! (`D_6 = 244 B / D_9 = 180 B`, both `mod 64 = 52`) on both `SIGHASH_ALL (0x01)` and
//! `SIGHASH_ALL | ANYONECANPAY (0x81)`:
//!
//! - `tags-79-h256-turbo` (`W1a`: `P2ad | F21a | J4i | F1 | POPx2`): `D = [58, 59x5, 58, 59x2]`,
//!   `mu_cap = 1`, `EpochWidth::Bits20`, `78.854 b` all-18-key, `~8.6 M` expected tries.
//! - `tags-85-h256` (`W2-Opt9`: `F1 | P2ad | F21a | P2ad | F1 | POPx3`): `D = [58, 59x5, 58, 59, 58]`,
//!   `mu_cap = 4`, `EpochWidth::Bits28`, `~85.0 b` (`84.844 b` D52) all-18-key, `~929 M` expected tries.
//! - `tags-87-h256` (`W1a`: `P2ad | F21a | J4i | F1 | POPx2`): `D = [58, 59x5, 58, 59, 58]`,
//!   `mu_cap = 1`, `EpochWidth::Bits28`, `86.844 b` all-18-key, `~2.21 B` expected tries.

#![allow(
    clippy::indexing_slicing,
    reason = "fixed-size gate/tag arrays (H_GATES = 9, G_TAGS = 4) and checked pool/slice bounds"
)]

use std::collections::HashSet;

use bitcoin::hashes::{sha256, sha256d, Hash};
use bitcoin::transaction::Version;
use bitcoin::{
    absolute::LockTime, Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Witness,
};
use zeroize::{ZeroizeOnDrop, Zeroizing};

use crate::derive::{self, VaultKey};
pub use crate::kind::{LockKind, TagSchedule, TagsH256Layout};
use crate::pins::{
    MAX_STANDARD_P2WSH_ITEM, MAX_STANDARD_P2WSH_ITEMS, MAX_STANDARD_P2WSH_SCRIPT, OPENING_MAX,
};
use crate::predicate::{self, bounds, check_windows, id_parts, lookup, signed_table, R};
use crate::script::{
    count_ops, encode_num, num, push, separators_after, tokenize, MAX_OPS, OP_1, OP_15, OP_2DROP,
    OP_2DUP, OP_3DUP, OP_ABS, OP_CHECKMULTISIGVERIFY, OP_CHECKSIGVERIFY, OP_CODESEPARATOR, OP_DROP,
    OP_EQUALVERIFY, OP_HASH160, OP_HASH256, OP_PICK, OP_RIPEMD160, OP_ROLL, OP_SHA256, OP_SIZE,
    OP_SUB,
};
use crate::spend::{Funding, SpendMode};
use crate::tx::{bip143_digest, p2wsh_script_pubkey, SIGHASH_ALL, SIGHASH_ALL_ANYONECANPAY};
use crate::u256::{N as SECP_N, U256};
use crate::{ec, Network, QsbError};

/// Single-bank commitment pool size (`N = 91`).
pub const N_POOL: usize = 91;
/// Star-topology gates (`D_0 .. D_8` paired against Hub `D_9`).
pub const H_GATES: usize = 9;
/// Tag count (`g = 4`).
pub const G_TAGS: usize = 4;
/// Tag-stack margin `m = 5` (`A(4)..A(8)` sit between pool boundary and `Tag(0..3)`).
pub const TAG_MARGIN: usize = 5;
/// Trailing truthy push size (`PUSH(17)` = `18 B`) aligning `D_6 = 244 B` and `D_9 = 180 B` (`mod 64 = 52`).
pub const PAD_BYTES: usize = 18;
/// Zero-metadata `Dual-8` trailing push size (`PUSH(37)` = `38 B`, `D_6 = 264 B / D_9 = 200 B`, `mod 64 = 8`).
pub const DUAL8_PAD_BYTES: usize = 38;
/// Exact compiled witnessScript byte size at `PAD_BYTES = 18` (`<= 3,600 B`).
pub const SCRIPT_BYTES: usize = 3_345;
/// Exact constant script body length between the 91 pool pushes and trailing pad push.
pub const BODY_BYTES: usize = 289;
/// Exact consensus non-push opcode count (`201 / 201`).
pub const SCRIPT_OPS: usize = 201;
/// Production window limits `[d_0 .. d_8]` for `tags-87-h256` (`86.844 b`, `mu_cap = 1`, Dual-52).
pub const LIMITS_87: [u8; H_GATES] = [58, 59, 59, 59, 59, 59, 58, 59, 58];
/// Production window limits `[d_0 .. d_8]` for `tags-85-h256` (`W2-Opt9`, `mu_cap = 4`, Dual-52).
pub const LIMITS_85: [u8; H_GATES] = [58, 59, 59, 59, 59, 59, 58, 59, 58];
/// Production window limits `[d_0 .. d_8]` for `tags-79-h256-turbo` (`78.854 b`, `mu_cap = 1`, Dual-52).
pub const LIMITS_79_TURBO: [u8; H_GATES] = [58, 59, 59, 59, 59, 59, 58, 59, 59];
/// Tightest Dual-52 gate (`D_6 = 244 B`, `mod 64 = 52`).
pub const TIGHT_GATE: usize = 6;
/// Witness stack items excluding `witnessScript` (`W[0..51]`, plus `W[52] = witnessScript` = 53 wire items).
pub const WITNESS_STACK_ITEMS: usize = 52;
/// Maximum allowed `mu_cap` (`>= 1`, bounded so security loss `log2(mu_cap)` stays explicit).
pub const MAX_MU_CAP: u32 = 64;

/// Exact witness indices `(Sigma_i, T_i, A_i, B_i)` for gates `0..9` in the 52-item stack `W[0..51]`.
pub(crate) const WITNESS_POSITIONS: [(usize, usize, usize, usize); H_GATES] = [
    (12, 13, 29, 28), // gate 0
    (11, 14, 30, 27), // gate 1
    (10, 15, 31, 26), // gate 2
    (9, 16, 32, 25),  // gate 3
    (8, 17, 37, 24),  // gate 4 (A4..A8 sit at W[37..=41], above Tag3..Tag0 at W[33..=36])
    (7, 18, 38, 23),  // gate 5
    (4, 19, 39, 5),   // gate 6
    (2, 20, 40, 3),   // gate 7
    (0, 21, 41, 1),   // gate 8
];

/// Audit a witnessScript at the tokenized opcode level to guarantee ZERO `OP_RIPEMD160` (`0xa6`),
/// ZERO `OP_SHA1` (`0xa7`), and ZERO `OP_HASH160` (`0xa9`) opcodes (ignores push payload bytes).
pub fn assert_zero_ripemd(script: &[u8]) -> Result<(), QsbError> {
    const OP_SHA1: u8 = 0xa7;
    let tokens = tokenize(script)?;
    for tok in tokens {
        if tok.data.is_none() && matches!(tok.op, OP_RIPEMD160 | OP_SHA1 | OP_HASH160) {
            return Err(QsbError::Setup(format!(
                "zero-RIPEMD script contains forbidden opcode 0x{:02x} at byte {}",
                tok.op, tok.pos
            )));
        }
    }
    Ok(())
}

#[inline]
fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    sha256::Hash::hash(data).to_byte_array()
}

#[inline]
fn hash256_bytes(data: &[u8]) -> [u8; 32] {
    sha256d::Hash::hash(data).to_byte_array()
}

fn div_small(a: &U256, d: u64) -> U256 {
    let mut out = [0u64; 4];
    let mut rem = 0u128;
    for (o, limb) in out.iter_mut().rev().zip(a.0.iter().rev()) {
        let cur = (rem << 64) | u128::from(*limb);
        *o = u64::try_from(cur / u128::from(d)).unwrap_or(0);
        rem = cur % u128::from(d);
    }
    U256(out)
}

fn mul_small(a: &U256, m: u64) -> U256 {
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    for (o, limb) in out.iter_mut().zip(a.0.iter()) {
        let cur = u128::from(*limb) * u128::from(m) + carry;
        *o = u64::try_from(cur & u128::from(u64::MAX)).unwrap_or(0);
        carry = cur >> 64;
    }
    U256(out)
}

/// Deterministic cell-based scalar derivation for single-bank `N = 91`: partitions
/// `(L_59, n/2 - L_59]` into `91` equal cells of width `W > 2*L_59`, Fisher-Yates shuffles the
/// cells, and draws one jittered scalar per cell so all `2*91` signed scalars remain strictly
/// more than `2*L_59` apart. All secret temporaries are wiped on drop.
fn derive_scalars(seed: &[u8; 32], domain: &[u8]) -> Result<Zeroizing<Vec<U256>>, QsbError> {
    let (_, l_max) = bounds(59)?;
    let half = SECP_N.shr(1);
    let two_l = l_max.shl(1);
    let lo = l_max.overflowing_add(&U256::ONE).0;
    let hi = half.overflowing_sub(&l_max).0;
    let span = hi.overflowing_sub(&lo).0;
    let width = div_small(&span, N_POOL as u64);
    let spread = width
        .overflowing_sub(&two_l)
        .0
        .overflowing_sub(&U256::ONE)
        .0;

    let mut msg = Zeroizing::new(Vec::with_capacity(32 + domain.len() + 16));
    let mut cells = Zeroizing::new(core::array::from_fn::<usize, N_POOL, _>(|i| i));
    for i in (1..N_POOL).rev() {
        msg.clear();
        msg.extend_from_slice(seed);
        msg.extend_from_slice(domain);
        msg.extend_from_slice(&(i as u64).to_le_bytes());
        let h = Zeroizing::new(sha256_bytes(&msg));
        let mut r_bytes = Zeroizing::new([0u8; 8]);
        r_bytes.copy_from_slice(&h[..8]);
        let r = usize::try_from(u64::from_le_bytes(*r_bytes) % (i as u64 + 1)).unwrap_or(0);
        cells.swap(i, r);
    }

    let sb = spread.bits();
    let shift = 256u32.saturating_sub(sb.saturating_sub(1));
    let mut scalars = Zeroizing::new(Vec::with_capacity(N_POOL));
    for (i, &cell) in cells.iter().enumerate() {
        msg.clear();
        msg.extend_from_slice(seed);
        msg.extend_from_slice(domain);
        msg.extend_from_slice(b"/scalar");
        msg.extend_from_slice(&(i as u64).to_le_bytes());
        let h = Zeroizing::new(sha256_bytes(&msg));
        let raw_off = Zeroizing::new(U256::from_be_bytes(&h));
        let off = Zeroizing::new(raw_off.shr(shift));
        scalars.push(
            lo.overflowing_add(&mul_small(&width, cell as u64))
                .0
                .overflowing_add(&off)
                .0,
        );
    }
    check_windows(&scalars, 59)?;
    Ok(scalars)
}

#[inline]
fn select_bit(mut x: u64, mut k: usize) -> usize {
    while k > 0 {
        x &= x - 1;
        k -= 1;
    }
    x.trailing_zeros() as usize
}

#[inline]
fn take_elem_mask(mask: u128, e: usize) -> Option<(usize, u128)> {
    if e >= N_POOL || (mask >> e) & 1 == 0 {
        return None;
    }
    let r = (mask & ((1u128 << e) - 1)).count_ones() as usize;
    Some((r, mask & !(1u128 << e)))
}

#[inline]
fn take_rank_mask(mask: u128, plen: usize, r: i64) -> Option<(usize, u128)> {
    let r = usize::try_from(r).ok()?;
    if r >= plen {
        return None;
    }
    let lo = u64::try_from(mask & u128::from(u64::MAX)).unwrap_or(0);
    let lc = lo.count_ones() as usize;
    let e = if r < lc {
        select_bit(lo, r)
    } else {
        64 + select_bit((mask >> 64) as u64, r - lc)
    };
    Some((e, mask & !(1u128 << e)))
}

/// Evaluate the `g = 4` tag schedule (`W1a` or `W2-Opt9`) on gate-indexed openings `entries[0..9]`
/// in pool `0..91`. Returns `(tags[0..4], w_nums[0..9])`.
pub fn eval_schedule(
    schedule: TagSchedule,
    entries: &[usize; H_GATES],
) -> Option<([usize; G_TAGS], [usize; H_GATES])> {
    let mut mask: u128 = (1u128 << N_POOL) - 1;
    let mut plen = N_POOL;

    let take_e = |mask: &mut u128, plen: &mut usize, elem: usize| -> Option<usize> {
        let (r, next) = take_elem_mask(*mask, elem)?;
        *mask = next;
        *plen -= 1;
        Some(r)
    };
    let take_r = |mask: &mut u128, plen: &mut usize, r: i64| -> Option<usize> {
        let (e, next) = take_rank_mask(*mask, *plen, r)?;
        *mask = next;
        *plen -= 1;
        Some(e)
    };

    let mut w = [0usize; H_GATES];
    let mut tags = [0usize; G_TAGS];

    match schedule {
        TagSchedule::W1a => {
            // Group 1 — P2_abs_def(0, 1) (top = 0)
            let r1 = take_e(&mut mask, &mut plen, entries[1])?;
            let w1 = r1 + 3;
            let r0 = take_e(&mut mask, &mut plen, entries[0])?;
            let w0 = r0 + 2;
            w[0] = w0;
            w[1] = w1;
            let ta = i64::try_from(w0.abs_diff(w1)).ok()?;

            // Group 2 — F21_abs(2, 3, 4) (top = 1: [ta]): immediate tag(0) from w4 - 3, deferred tb = |w2 - w3|
            let r4 = take_e(&mut mask, &mut plen, entries[4])?;
            let w4 = r4 + 6;
            let r3 = take_e(&mut mask, &mut plen, entries[3])?;
            let w3 = r3 + 5;
            let r2 = take_e(&mut mask, &mut plen, entries[2])?;
            let w2 = r2 + 4;
            w[2] = w2;
            w[3] = w3;
            w[4] = w4;
            tags[0] = take_r(&mut mask, &mut plen, i64::try_from(w4).ok()? - 3)?;
            let tb = i64::try_from(w2.abs_diff(w3)).ok()?;

            // Group 3 — J4_imm(5, 6, 7) (top = 2: [ta, tb]): immediate tag(1) from (w5 - w6 + w7) - 2
            let r7 = take_e(&mut mask, &mut plen, entries[7])?;
            let w7 = r7 + 7;
            let r6 = take_e(&mut mask, &mut plen, entries[6])?;
            let w6 = r6 + 6;
            let r5 = take_e(&mut mask, &mut plen, entries[5])?;
            let w5 = r5 + 5;
            w[5] = w5;
            w[6] = w6;
            w[7] = w7;
            let j4 = i64::try_from(w5).ok()? - i64::try_from(w6).ok()? + i64::try_from(w7).ok()?;
            tags[1] = take_r(&mut mask, &mut plen, j4 - 2)?;

            // Group 4 — F1(8) (top = 2: [ta, tb])
            let r8 = take_e(&mut mask, &mut plen, entries[8])?;
            w[8] = r8 + 2;

            // Deferred tags LIFO: tag(2) from tb - 1, tag(3) from ta
            tags[2] = take_r(&mut mask, &mut plen, tb - 1)?;
            tags[3] = take_r(&mut mask, &mut plen, ta)?;
        }
        TagSchedule::W2Opt9 => {
            // Group 1 — F1(0) (top = 0)
            let r0 = take_e(&mut mask, &mut plen, entries[0])?;
            w[0] = r0;

            // Group 2 — P2_abs_def(1, 2) (top = 0)
            let r2 = take_e(&mut mask, &mut plen, entries[2])?;
            let w2 = r2 + 3;
            let r1 = take_e(&mut mask, &mut plen, entries[1])?;
            let w1 = r1 + 2;
            w[1] = w1;
            w[2] = w2;
            let ta = i64::try_from(w1.abs_diff(w2)).ok()?;

            // Group 3 — F21_abs(3, 4, 5) (top = 1: [ta]): immediate tag(0) from w5 - 3, deferred tb = |w3 - w4|
            let r5 = take_e(&mut mask, &mut plen, entries[5])?;
            let w5 = r5 + 6;
            let r4 = take_e(&mut mask, &mut plen, entries[4])?;
            let w4 = r4 + 5;
            let r3 = take_e(&mut mask, &mut plen, entries[3])?;
            let w3 = r3 + 4;
            w[3] = w3;
            w[4] = w4;
            w[5] = w5;
            tags[0] = take_r(&mut mask, &mut plen, i64::try_from(w5).ok()? - 3)?;
            let tb = i64::try_from(w3.abs_diff(w4)).ok()?;

            // Group 4 — P2_abs_def(6, 7) (top = 2: [ta, tb]): deferred tc = |w6 - w7|
            let r7 = take_e(&mut mask, &mut plen, entries[7])?;
            let w7 = r7 + 5;
            let r6 = take_e(&mut mask, &mut plen, entries[6])?;
            let w6 = r6 + 4;
            w[6] = w6;
            w[7] = w7;
            let tc = i64::try_from(w6.abs_diff(w7)).ok()?;

            // Group 5 — F1(8) (top = 3: [ta, tb, tc])
            let r8 = take_e(&mut mask, &mut plen, entries[8])?;
            w[8] = r8 + 3;

            // Deferred tags LIFO: tag(1) from tc - 2, tag(2) from tb - 1, tag(3) from ta
            tags[1] = take_r(&mut mask, &mut plen, tc - 2)?;
            tags[2] = take_r(&mut mask, &mut plen, tb - 1)?;
            tags[3] = take_r(&mut mask, &mut plen, ta)?;
        }
    }

    Some((tags, w))
}

/// Inverse of [`eval_schedule`]: recover the 9 pool entries and 4 tags from witness numbers
/// `w_nums[0..9]` (carried in `W[42..=50]`), simulating the script's exact `OP_ROLL` sequence on `0..91`.
pub fn entries_of(
    schedule: TagSchedule,
    w_nums: &[usize; H_GATES],
) -> Option<([usize; H_GATES], [usize; G_TAGS])> {
    let mut pool: Vec<usize> = (0..N_POOL).collect();
    let take_at = |pool: &mut Vec<usize>, r: i64| -> Option<usize> {
        let r = usize::try_from(r).ok()?;
        if r >= pool.len() {
            return None;
        }
        Some(pool.remove(r))
    };

    let mut entries = [0usize; H_GATES];
    let mut tags = [0usize; G_TAGS];
    let wi = |i: usize| -> Option<i64> { i64::try_from(w_nums[i]).ok() };

    match schedule {
        TagSchedule::W1a => {
            // P2_abs_def(0, 1)
            entries[1] = take_at(&mut pool, wi(1)? - 3)?;
            entries[0] = take_at(&mut pool, wi(0)? - 2)?;
            let ta = i64::try_from(w_nums[0].abs_diff(w_nums[1])).ok()?;

            // F21_abs(2, 3, 4)
            entries[4] = take_at(&mut pool, wi(4)? - 6)?;
            entries[3] = take_at(&mut pool, wi(3)? - 5)?;
            entries[2] = take_at(&mut pool, wi(2)? - 4)?;
            tags[0] = take_at(&mut pool, wi(4)? - 3)?;
            let tb = i64::try_from(w_nums[2].abs_diff(w_nums[3])).ok()?;

            // J4_imm(5, 6, 7)
            entries[7] = take_at(&mut pool, wi(7)? - 7)?;
            entries[6] = take_at(&mut pool, wi(6)? - 6)?;
            entries[5] = take_at(&mut pool, wi(5)? - 5)?;
            let j4 = wi(5)? - wi(6)? + wi(7)?;
            tags[1] = take_at(&mut pool, j4 - 2)?;

            // F1(8)
            entries[8] = take_at(&mut pool, wi(8)? - 2)?;

            // Deferred tags LIFO: tb - 1, ta
            tags[2] = take_at(&mut pool, tb - 1)?;
            tags[3] = take_at(&mut pool, ta)?;
        }
        TagSchedule::W2Opt9 => {
            // F1(0)
            entries[0] = take_at(&mut pool, wi(0)?)?;

            // P2_abs_def(1, 2)
            entries[2] = take_at(&mut pool, wi(2)? - 3)?;
            entries[1] = take_at(&mut pool, wi(1)? - 2)?;
            let ta = i64::try_from(w_nums[1].abs_diff(w_nums[2])).ok()?;

            // F21_abs(3, 4, 5)
            entries[5] = take_at(&mut pool, wi(5)? - 6)?;
            entries[4] = take_at(&mut pool, wi(4)? - 5)?;
            entries[3] = take_at(&mut pool, wi(3)? - 4)?;
            tags[0] = take_at(&mut pool, wi(5)? - 3)?;
            let tb = i64::try_from(w_nums[3].abs_diff(w_nums[4])).ok()?;

            // P2_abs_def(6, 7)
            entries[7] = take_at(&mut pool, wi(7)? - 5)?;
            entries[6] = take_at(&mut pool, wi(6)? - 4)?;
            let tc = i64::try_from(w_nums[6].abs_diff(w_nums[7])).ok()?;

            // F1(8)
            entries[8] = take_at(&mut pool, wi(8)? - 3)?;

            // Deferred tags LIFO: tc - 2, tb - 1, ta
            tags[1] = take_at(&mut pool, tc - 2)?;
            tags[2] = take_at(&mut pool, tb - 1)?;
            tags[3] = take_at(&mut pool, ta)?;
        }
    }

    Some((entries, tags))
}

#[inline]
fn take_tag_hit(mask: u128, plen: usize, r: i64, rt: u128) -> Option<(u128, u128)> {
    let (e, next) = take_rank_mask(mask, plen, r)?;
    if (rt >> e) & 1 == 0 {
        return None;
    }
    Some((next, rt & !(1u128 << e)))
}

#[allow(
    clippy::too_many_lines,
    reason = "unrolled 9! branch-and-bound permutation counter for W1a"
)]
fn arrangements_cap_w1a(entries: &[usize; H_GATES], tag_mask: u128, cap: u32) -> u32 {
    let full = (1u128 << N_POOL) - 1;
    let mut found = 0u32;

    for (i1, &e1) in entries.iter().enumerate() {
        let Some((r1, m1)) = take_elem_mask(full, e1) else {
            continue;
        };
        let w1 = i64::try_from(r1 + 3).unwrap_or(0);
        let u1 = 1u16 << i1;
        for (i0, &e0) in entries.iter().enumerate() {
            if (u1 >> i0) & 1 != 0 {
                continue;
            }
            let Some((r0, m2)) = take_elem_mask(m1, e0) else {
                continue;
            };
            let ta = (i64::try_from(r0 + 2).unwrap_or(0) - w1).abs();
            // Deferred POP(ta) pops from a pool of size N_POOL - 12 = 79.
            if ta >= i64::try_from(N_POOL - 12).unwrap_or(0) {
                continue;
            }
            let u2 = u1 | (1u16 << i0);
            for (i4, &e4) in entries.iter().enumerate() {
                if (u2 >> i4) & 1 != 0 {
                    continue;
                }
                let Some((r4, m3)) = take_elem_mask(m2, e4) else {
                    continue;
                };
                let w4 = i64::try_from(r4 + 6).unwrap_or(0);
                // Immediate tag(0) pops rank (w4 - 3) from pool of size N_POOL - 5 = 86.
                if w4 - 3 >= i64::try_from(N_POOL - 5).unwrap_or(0) {
                    continue;
                }
                let u3 = u2 | (1u16 << i4);
                for (i3, &e3) in entries.iter().enumerate() {
                    if (u3 >> i3) & 1 != 0 {
                        continue;
                    }
                    let Some((r3, m4)) = take_elem_mask(m3, e3) else {
                        continue;
                    };
                    let w3 = i64::try_from(r3 + 5).unwrap_or(0);
                    let u4 = u3 | (1u16 << i3);
                    for (i2, &e2) in entries.iter().enumerate() {
                        if (u4 >> i2) & 1 != 0 {
                            continue;
                        }
                        let Some((r2, m5)) = take_elem_mask(m4, e2) else {
                            continue;
                        };
                        let w2 = i64::try_from(r2 + 4).unwrap_or(0);
                        let tb = (w2 - w3).abs();
                        // Deferred POP(tb) pops rank (tb - 1) from pool of size N_POOL - 11 = 80.
                        if tb < 1 || tb > i64::try_from(N_POOL - 11).unwrap_or(0) {
                            continue;
                        }
                        let Some((m6, rt1)) = take_tag_hit(m5, N_POOL - 5, w4 - 3, tag_mask) else {
                            continue;
                        };
                        let u5 = u4 | (1u16 << i2);
                        for (i7, &e7) in entries.iter().enumerate() {
                            if (u5 >> i7) & 1 != 0 {
                                continue;
                            }
                            let Some((r7, m7)) = take_elem_mask(m6, e7) else {
                                continue;
                            };
                            let w7 = i64::try_from(r7 + 7).unwrap_or(0);
                            let u6 = u5 | (1u16 << i7);
                            for (i6, &e6) in entries.iter().enumerate() {
                                if (u6 >> i6) & 1 != 0 {
                                    continue;
                                }
                                let Some((r6, m8)) = take_elem_mask(m7, e6) else {
                                    continue;
                                };
                                let w6 = i64::try_from(r6 + 6).unwrap_or(0);
                                let u7 = u6 | (1u16 << i6);
                                for (i5, &e5) in entries.iter().enumerate() {
                                    if (u7 >> i5) & 1 != 0 {
                                        continue;
                                    }
                                    let Some((r5, m9)) = take_elem_mask(m8, e5) else {
                                        continue;
                                    };
                                    let w5 = i64::try_from(r5 + 5).unwrap_or(0);
                                    let j4 = w5 - w6 + w7;
                                    let Some((m10, rt2)) =
                                        take_tag_hit(m9, N_POOL - 9, j4 - 2, rt1)
                                    else {
                                        continue;
                                    };
                                    let u8 = u7 | (1u16 << i5);
                                    let i8 = (!u8).trailing_zeros() as usize;
                                    let Some((_, m11)) = take_elem_mask(m10, entries[i8]) else {
                                        continue;
                                    };
                                    let Some((m12, rt3)) =
                                        take_tag_hit(m11, N_POOL - 11, tb - 1, rt2)
                                    else {
                                        continue;
                                    };
                                    let Some((_, rt4)) = take_tag_hit(m12, N_POOL - 12, ta, rt3)
                                    else {
                                        continue;
                                    };
                                    if rt4 == 0 {
                                        found += 1;
                                        if found >= cap {
                                            return found;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    found
}

#[allow(
    clippy::too_many_lines,
    reason = "unrolled 9! branch-and-bound permutation counter for W2-Opt9"
)]
fn arrangements_cap_w2_opt9(entries: &[usize; H_GATES], tag_mask: u128, cap: u32) -> u32 {
    let full = (1u128 << N_POOL) - 1;
    let mut found = 0u32;

    for (i0, &e0) in entries.iter().enumerate() {
        let Some((_, m1)) = take_elem_mask(full, e0) else {
            continue;
        };
        let u1 = 1u16 << i0;
        for (i2, &e2) in entries.iter().enumerate() {
            if (u1 >> i2) & 1 != 0 {
                continue;
            }
            let Some((r2, m2)) = take_elem_mask(m1, e2) else {
                continue;
            };
            let w2 = i64::try_from(r2 + 3).unwrap_or(0);
            let u2 = u1 | (1u16 << i2);
            for (i1, &e1) in entries.iter().enumerate() {
                if (u2 >> i1) & 1 != 0 {
                    continue;
                }
                let Some((r1, m3)) = take_elem_mask(m2, e1) else {
                    continue;
                };
                let ta = (i64::try_from(r1 + 2).unwrap_or(0) - w2).abs();
                // Deferred POP(ta) pops rank ta from pool of size N_POOL - 12 = 79.
                if ta >= i64::try_from(N_POOL - 12).unwrap_or(0) {
                    continue;
                }
                let u3 = u2 | (1u16 << i1);
                for (i5, &e5) in entries.iter().enumerate() {
                    if (u3 >> i5) & 1 != 0 {
                        continue;
                    }
                    let Some((r5, m4)) = take_elem_mask(m3, e5) else {
                        continue;
                    };
                    let w5 = i64::try_from(r5 + 6).unwrap_or(0);
                    // Immediate tag(0) pops rank (w5 - 3) from pool of size N_POOL - 6 = 85.
                    if w5 - 3 >= i64::try_from(N_POOL - 6).unwrap_or(0) {
                        continue;
                    }
                    let u4 = u3 | (1u16 << i5);
                    for (i4, &e4) in entries.iter().enumerate() {
                        if (u4 >> i4) & 1 != 0 {
                            continue;
                        }
                        let Some((r4, m5)) = take_elem_mask(m4, e4) else {
                            continue;
                        };
                        let w4 = i64::try_from(r4 + 5).unwrap_or(0);
                        let u5 = u4 | (1u16 << i4);
                        for (i3, &e3) in entries.iter().enumerate() {
                            if (u5 >> i3) & 1 != 0 {
                                continue;
                            }
                            let Some((r3, m6)) = take_elem_mask(m5, e3) else {
                                continue;
                            };
                            let w3 = i64::try_from(r3 + 4).unwrap_or(0);
                            let tb = (w3 - w4).abs();
                            // Deferred POP(tb) pops rank (tb - 1) from pool of size N_POOL - 11 = 80.
                            if tb < 1 || tb > i64::try_from(N_POOL - 11).unwrap_or(0) {
                                continue;
                            }
                            let Some((m7, rt1)) = take_tag_hit(m6, N_POOL - 6, w5 - 3, tag_mask)
                            else {
                                continue;
                            };
                            let u6 = u5 | (1u16 << i3);
                            for (i7, &e7) in entries.iter().enumerate() {
                                if (u6 >> i7) & 1 != 0 {
                                    continue;
                                }
                                let Some((r7, m8)) = take_elem_mask(m7, e7) else {
                                    continue;
                                };
                                let w7 = i64::try_from(r7 + 5).unwrap_or(0);
                                let u7 = u6 | (1u16 << i7);
                                for (i6, &e6) in entries.iter().enumerate() {
                                    if (u7 >> i6) & 1 != 0 {
                                        continue;
                                    }
                                    let Some((r6, m9)) = take_elem_mask(m8, e6) else {
                                        continue;
                                    };
                                    let w6 = i64::try_from(r6 + 4).unwrap_or(0);
                                    let tc = (w6 - w7).abs();
                                    // Deferred POP(tc) pops rank (tc - 2) from pool of size N_POOL - 10 = 81.
                                    if tc < 2 || tc - 2 >= i64::try_from(N_POOL - 10).unwrap_or(0) {
                                        continue;
                                    }
                                    let u8 = u7 | (1u16 << i6);
                                    let i8 = (!u8).trailing_zeros() as usize;
                                    let Some((_, m10)) = take_elem_mask(m9, entries[i8]) else {
                                        continue;
                                    };
                                    let Some((m11, rt2)) =
                                        take_tag_hit(m10, N_POOL - 10, tc - 2, rt1)
                                    else {
                                        continue;
                                    };
                                    let Some((m12, rt3)) =
                                        take_tag_hit(m11, N_POOL - 11, tb - 1, rt2)
                                    else {
                                        continue;
                                    };
                                    let Some((_, rt4)) = take_tag_hit(m12, N_POOL - 12, ta, rt3)
                                    else {
                                        continue;
                                    };
                                    if rt4 == 0 {
                                        found += 1;
                                        if found >= cap {
                                            return found;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    found
}

/// Fast branch-and-bound arrangement counter `mu` (capped at `cap`) over all `9! = 362,880`
/// permutations of `entries` for `schedule`, pruning immediately on deferred-tag bounds and each
/// immediate tag check.
pub fn arrangements_cap(
    schedule: TagSchedule,
    entries: &[usize; H_GATES],
    tags: &[usize; G_TAGS],
    cap: u32,
) -> u32 {
    if cap == 0 || entries.iter().chain(tags.iter()).any(|&idx| idx >= N_POOL) {
        return 0;
    }
    let mut entry_mask = 0u128;
    for &e in entries {
        entry_mask |= 1u128 << e;
    }
    if entry_mask.count_ones() != 9 {
        return 0;
    }
    let mut tag_mask = 0u128;
    for &t in tags {
        tag_mask |= 1u128 << t;
    }
    if tag_mask.count_ones() != 4 || (entry_mask & tag_mask) != 0 {
        return 0;
    }

    match schedule {
        TagSchedule::W1a => arrangements_cap_w1a(entries, tag_mask, cap),
        TagSchedule::W2Opt9 => arrangements_cap_w2_opt9(entries, tag_mask, cap),
    }
}

/// Release-gate disclosure check for `TagsH256Layout`: verifies 9 distinct pool entries in `0..91`,
/// valid `layout.schedule` execution, and `1 <= mu <= layout.mu_cap`. Returns `(w_nums, tags, mu)`.
pub fn check_disclosure(
    layout: &TagsH256Layout,
    entries: &[usize],
) -> Result<([usize; H_GATES], [usize; G_TAGS], u32), QsbError> {
    if layout.mu_cap == 0 || layout.mu_cap > MAX_MU_CAP {
        return Err(QsbError::Gate(format!(
            "tags-h256 invalid mu_cap={} (expected 1..={MAX_MU_CAP})",
            layout.mu_cap
        )));
    }
    let arr: [usize; H_GATES] = entries
        .try_into()
        .map_err(|_| QsbError::Gate("tags-h256 expects 9 entries".into()))?;
    let mut seen = 0u128;
    for &e in &arr {
        if e >= N_POOL || (seen >> e) & 1 != 0 {
            return Err(QsbError::Gate(
                "tags-h256 entries out of range or repeated".into(),
            ));
        }
        seen |= 1u128 << e;
    }
    let (tags, w_nums) = eval_schedule(layout.schedule, &arr)
        .ok_or_else(|| QsbError::Gate("tags-h256 schedule failed".into()))?;
    let mu = arrangements_cap(
        layout.schedule,
        &arr,
        &tags,
        layout.mu_cap.saturating_add(1),
    );
    if mu == 0 || mu > layout.mu_cap {
        return Err(QsbError::Gate(format!(
            "tags-h256 selection leaves {mu} arrangements (cap is {})",
            layout.mu_cap
        )));
    }
    Ok((w_nums, tags, mu))
}

/// Standardness bounds check helper for a `TagsH256` witness (excluding `witnessScript`).
pub(crate) fn check_witness_standard(script: &[u8], items: &[&[u8]]) -> Result<(), QsbError> {
    if script.len() > MAX_STANDARD_P2WSH_SCRIPT
        || items.len() > MAX_STANDARD_P2WSH_ITEMS
        || items.iter().any(|x| x.len() > MAX_STANDARD_P2WSH_ITEM)
    {
        return Err(QsbError::Gate("the witness is not standard".into()));
    }
    if items.len() != WITNESS_STACK_ITEMS {
        return Err(QsbError::Gate(format!(
            "tags-h256 witness has {} items, expected {WITNESS_STACK_ITEMS}",
            items.len()
        )));
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Lab {
    Sigma(usize),
    A(usize),
    B(usize),
    T(usize),
    Dummy,
    M15,
    Tag(usize),
    Idx(usize),
}

/// Build the pure-SHA-256 (`N = 91, g = 4, H = 9, m = 5`) witnessScript for `layout` (`W1a` or
/// `W2-Opt9`) from 91 unique 32-byte `OP_HASH256` commitments, owner compressed pubkey, and
/// deterministic tail pad seed. Audits `[64..=73]` DER dead zone across all 9 gates, zero
/// `OP_HASH160`/`OP_RIPEMD160`/`OP_SHA1`, script size `<= 3,600 B`, and consensus ops `<= 201`.
#[allow(
    clippy::too_many_lines,
    reason = "sequential Bitcoin Script emission with symbolic stack tracking and dead-zone audit"
)]
pub fn build_script(
    layout: &TagsH256Layout,
    owner_pk: &[u8; 33],
    coms: &[[u8; 32]],
    pad_seed: &[u8; 32],
) -> Result<Vec<u8>, QsbError> {
    if !matches!(layout.sighash_type, SIGHASH_ALL | SIGHASH_ALL_ANYONECANPAY) {
        return Err(QsbError::Setup(format!(
            "tags-h256 unsupported sighash_type=0x{:02x} (expected 0x01 or 0x81)",
            layout.sighash_type
        )));
    }
    if layout.mu_cap == 0 || layout.mu_cap > MAX_MU_CAP {
        return Err(QsbError::Setup(format!(
            "tags-h256 invalid mu_cap={} (expected 1..={MAX_MU_CAP})",
            layout.mu_cap
        )));
    }
    if coms.len() != N_POOL {
        return Err(QsbError::Setup(format!(
            "tags-h256 commitment pool size {} != {N_POOL}",
            coms.len()
        )));
    }
    if !matches!(owner_pk[0], 0x02 | 0x03) {
        return Err(QsbError::Setup(
            "tags-h256 invalid compressed owner pubkey prefix".into(),
        ));
    }
    for &di in &layout.d {
        let _ = bounds(di)?;
    }
    let mut seen_coms = HashSet::with_capacity(N_POOL);
    for c in coms {
        if !seen_coms.insert(*c) {
            return Err(QsbError::Setup(
                "tags-h256 duplicate commitment in pool".into(),
            ));
        }
    }

    // Witness stack below the pool (W[0..50]): 51 items with m = 5 tag-stack margin (A4..A8 above Tag3..Tag0).
    let mut below: Vec<Lab> = vec![
        Lab::Sigma(8),
        Lab::B(8),
        Lab::Sigma(7),
        Lab::B(7),
        Lab::Sigma(6),
        Lab::B(6),
        Lab::Dummy,
        Lab::Sigma(5),
        Lab::Sigma(4),
        Lab::Sigma(3),
        Lab::Sigma(2),
        Lab::Sigma(1),
        Lab::Sigma(0),
        Lab::T(0),
        Lab::T(1),
        Lab::T(2),
        Lab::T(3),
        Lab::T(4),
        Lab::T(5),
        Lab::T(6),
        Lab::T(7),
        Lab::T(8),
        Lab::M15,
        Lab::B(5),
        Lab::B(4),
        Lab::B(3),
        Lab::B(2),
        Lab::B(1),
        Lab::B(0),
        Lab::A(0),
        Lab::A(1),
        Lab::A(2),
        Lab::A(3),
        Lab::Tag(3),
        Lab::Tag(2),
        Lab::Tag(1),
        Lab::Tag(0),
        Lab::A(4),
        Lab::A(5),
        Lab::A(6),
        Lab::A(7),
        Lab::A(8),
        Lab::Idx(8),
        Lab::Idx(7),
        Lab::Idx(6),
        Lab::Idx(5),
        Lab::Idx(4),
        Lab::Idx(3),
        Lab::Idx(2),
        Lab::Idx(1),
        Lab::Idx(0),
    ];

    let mut s = Vec::with_capacity(SCRIPT_BYTES + 32);
    // 1. Owner ECDSA signature check (SIGHASH_ALL)
    s.extend(push(owner_pk));
    s.push(OP_CHECKSIGVERIFY);

    // 2. Single-bank commitment pool of N = 91 32-byte OP_HASH256 commitments (pushed C_90 down to C_0)
    for c in coms.iter().rev() {
        s.extend(push(c));
    }

    // 3. Tag schedule phase (25 tag ops, g = 4)
    let mut pool = N_POOL;
    let mut top = 0usize;

    let depth_of = |below: &[Lab], pool: usize, top: usize, lab: Lab| -> Result<i64, QsbError> {
        let pos = below
            .iter()
            .position(|x| *x == lab)
            .ok_or_else(|| QsbError::Setup(format!("tags-h256 missing stack label {lab:?}")))?;
        i64::try_from(top + pool + below.len() - 1 - pos)
            .map_err(|_| QsbError::Setup("stack depth overflow".into()))
    };

    let roll_label = |s: &mut Vec<u8>,
                      below: &mut Vec<Lab>,
                      pool: usize,
                      top: &mut usize,
                      lab: Lab|
     -> Result<(), QsbError> {
        let d = depth_of(below, pool, *top, lab)?;
        s.extend(num(d));
        s.push(OP_ROLL);
        below.retain(|x| *x != lab);
        *top += 1;
        Ok(())
    };

    let check_open = |s: &mut Vec<u8>,
                      below: &[Lab],
                      pool: &mut usize,
                      top: &mut usize,
                      gate: usize|
     -> Result<(), QsbError> {
        s.push(OP_ROLL);
        *pool -= 1;
        let d = depth_of(below, *pool, *top, Lab::Sigma(gate))?;
        s.extend(num(d));
        s.extend([OP_PICK, OP_HASH256, OP_EQUALVERIFY]);
        *top -= 1;
        Ok(())
    };

    let check_tag = |s: &mut Vec<u8>,
                     below: &mut Vec<Lab>,
                     pool: &mut usize,
                     top: &mut usize,
                     tag_id: usize|
     -> Result<(), QsbError> {
        s.push(OP_ROLL);
        *pool -= 1;
        let d = depth_of(below, *pool, *top, Lab::Tag(tag_id))?;
        s.extend(num(d));
        s.extend([OP_ROLL, OP_SHA256, OP_EQUALVERIFY]);
        below.retain(|x| *x != Lab::Tag(tag_id));
        *top -= 1;
        Ok(())
    };

    match layout.schedule {
        TagSchedule::W1a => {
            // Group 1 — P2_abs_def(0, 1): 2DUP -> open(1), open(0) -> SUB ABS (deferred ta = |w0 - w1|)
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(0))?;
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(1))?;
            s.push(OP_2DUP);
            top += 2;
            check_open(&mut s, &below, &mut pool, &mut top, 1)?;
            check_open(&mut s, &below, &mut pool, &mut top, 0)?;
            s.extend([OP_SUB, OP_ABS]);
            top -= 1;

            // Group 2 — F21_abs(2, 3, 4): 3DUP -> open(4), open(3), open(2) -> immediate tag(0) -> SUB ABS (deferred tb = |w2 - w3|)
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(2))?;
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(3))?;
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(4))?;
            s.push(OP_3DUP);
            top += 3;
            check_open(&mut s, &below, &mut pool, &mut top, 4)?;
            check_open(&mut s, &below, &mut pool, &mut top, 3)?;
            check_open(&mut s, &below, &mut pool, &mut top, 2)?;
            check_tag(&mut s, &mut below, &mut pool, &mut top, 0)?;
            s.extend([OP_SUB, OP_ABS]);
            top -= 1;

            // Group 3 — J4_imm(5, 6, 7): 3DUP -> open(7), open(6), open(5) -> SUB SUB (w5 - w6 + w7) -> immediate tag(1)
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(5))?;
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(6))?;
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(7))?;
            s.push(OP_3DUP);
            top += 3;
            check_open(&mut s, &below, &mut pool, &mut top, 7)?;
            check_open(&mut s, &below, &mut pool, &mut top, 6)?;
            check_open(&mut s, &below, &mut pool, &mut top, 5)?;
            s.extend([OP_SUB, OP_SUB]);
            top -= 2;
            check_tag(&mut s, &mut below, &mut pool, &mut top, 1)?;

            // Group 4 — F1(8): open(8)
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(8))?;
            check_open(&mut s, &below, &mut pool, &mut top, 8)?;

            // Deferred tags LIFO: tag(2) from tb, tag(3) from ta
            check_tag(&mut s, &mut below, &mut pool, &mut top, 2)?;
            check_tag(&mut s, &mut below, &mut pool, &mut top, 3)?;
        }
        TagSchedule::W2Opt9 => {
            // Group 1 — F1(0): open(0)
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(0))?;
            check_open(&mut s, &below, &mut pool, &mut top, 0)?;

            // Group 2 — P2_abs_def(1, 2): 2DUP -> open(2), open(1) -> SUB ABS (deferred ta = |w1 - w2|)
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(1))?;
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(2))?;
            s.push(OP_2DUP);
            top += 2;
            check_open(&mut s, &below, &mut pool, &mut top, 2)?;
            check_open(&mut s, &below, &mut pool, &mut top, 1)?;
            s.extend([OP_SUB, OP_ABS]);
            top -= 1;

            // Group 3 — F21_abs(3, 4, 5): 3DUP -> open(5), open(4), open(3) -> immediate tag(0) -> SUB ABS (deferred tb = |w3 - w4|)
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(3))?;
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(4))?;
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(5))?;
            s.push(OP_3DUP);
            top += 3;
            check_open(&mut s, &below, &mut pool, &mut top, 5)?;
            check_open(&mut s, &below, &mut pool, &mut top, 4)?;
            check_open(&mut s, &below, &mut pool, &mut top, 3)?;
            check_tag(&mut s, &mut below, &mut pool, &mut top, 0)?;
            s.extend([OP_SUB, OP_ABS]);
            top -= 1;

            // Group 4 — P2_abs_def(6, 7): 2DUP -> open(7), open(6) -> SUB ABS (deferred tc = |w6 - w7|)
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(6))?;
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(7))?;
            s.push(OP_2DUP);
            top += 2;
            check_open(&mut s, &below, &mut pool, &mut top, 7)?;
            check_open(&mut s, &below, &mut pool, &mut top, 6)?;
            s.extend([OP_SUB, OP_ABS]);
            top -= 1;

            // Group 5 — F1(8): open(8)
            roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(8))?;
            check_open(&mut s, &below, &mut pool, &mut top, 8)?;

            // Deferred tags LIFO: tag(1) from tc, tag(2) from tb, tag(3) from ta
            check_tag(&mut s, &mut below, &mut pool, &mut top, 1)?;
            check_tag(&mut s, &mut below, &mut pool, &mut top, 2)?;
            check_tag(&mut s, &mut below, &mut pool, &mut top, 3)?;
        }
    }

    if top != 0 || pool != N_POOL - H_GATES - G_TAGS {
        return Err(QsbError::Setup("tags-h256 schedule stack imbalance".into()));
    }

    // 4. Star-topology gates 0..8 with interleaved OP_2DROPs and OP_SIZE OP_PICK
    for (i, &limit) in layout.d.iter().enumerate() {
        let b_pos = below
            .iter()
            .position(|x| *x == Lab::B(i))
            .ok_or_else(|| QsbError::Setup(format!("gate {i}: missing B({i})")))?;
        let raw = isize::from(limit) - isize::try_from(below.len()).unwrap_or(0)
            + isize::try_from(b_pos).unwrap_or(0);
        let sigma_first = (raw & 1) != 0;
        let target_pool = usize::try_from(raw - isize::from(sigma_first))
            .map_err(|_| QsbError::Setup(format!("gate {i}: negative target_pool")))?;
        if target_pool > pool {
            return Err(QsbError::Setup(format!(
                "gate {i}: unreachable target_pool={target_pool} from pool={pool}"
            )));
        }
        let diff = pool - target_pool;
        if !diff.is_multiple_of(2) {
            s.push(OP_DROP);
        }
        s.extend(std::iter::repeat_n(OP_2DROP, diff / 2));
        pool = target_pool;

        // Audit: zero pubkeys A/B may lie in the [64..=73] DER length dead zone.
        let st_len_at_size_pick = below.len() + pool + if sigma_first { 2 } else { 1 };
        for (idx, lab) in below.iter().enumerate() {
            if matches!(lab, Lab::A(_) | Lab::B(_)) {
                let dep = st_len_at_size_pick - 1 - idx;
                if (64..=73).contains(&dep) {
                    return Err(QsbError::Setup(format!(
                        "gate {i}: pubkey {lab:?} landed in [64..73] dead zone at depth {dep}"
                    )));
                }
            }
        }
        let b_dep = st_len_at_size_pick - 1 - b_pos;
        if b_dep != usize::from(limit) {
            return Err(QsbError::Setup(format!(
                "gate {i}: B depth {b_dep} != limit {limit}"
            )));
        }

        if sigma_first {
            let d_s = depth_of(&below, pool, 0, Lab::Sigma(i))?;
            s.extend(num(d_s));
            s.push(OP_PICK);
            let d_t = depth_of(&below, pool, 1, Lab::T(i))?;
            s.extend(num(d_t));
            s.extend([OP_PICK, OP_SIZE, OP_PICK, OP_CHECKSIGVERIFY]);
            let d_a = depth_of(&below, pool, 1, Lab::A(i))?;
            s.extend(num(d_a));
            s.extend([OP_PICK, OP_CHECKSIGVERIFY]);
        } else {
            let d_t = depth_of(&below, pool, 0, Lab::T(i))?;
            s.extend(num(d_t));
            s.extend([OP_PICK, OP_SIZE, OP_PICK, OP_CHECKSIGVERIFY]);
            let d_s = depth_of(&below, pool, 0, Lab::Sigma(i))?;
            s.extend(num(d_s));
            s.push(OP_PICK);
            let d_a = depth_of(&below, pool, 1, Lab::A(i))?;
            s.extend(num(d_a));
            s.extend([OP_PICK, OP_CHECKSIGVERIFY]);
        }

        if i + 1 < H_GATES {
            s.push(OP_CODESEPARATOR);
        }
    }

    if !pool.is_multiple_of(2) {
        s.push(OP_DROP);
    }
    s.extend(std::iter::repeat_n(OP_2DROP, pool / 2));
    s.push(OP_CODESEPARATOR);

    // 5. Star Hub D_9 checks: OP_15 CHECKMULTISIGVERIFY + 3x CHECKSIGVERIFY
    s.extend([
        OP_15,
        OP_CHECKMULTISIGVERIFY,
        OP_CHECKSIGVERIFY,
        OP_CHECKSIGVERIFY,
        OP_CHECKSIGVERIFY,
    ]);

    // 6. Trailing truthy push (18 B for Dual-52, 38 B for Dual-8 zero-metadata)
    match layout.pad_bytes {
        1 => s.push(OP_1),
        n if (3..=76).contains(&n) => {
            let payload_len = n - 1;
            let mut payload = vec![0u8; payload_len];
            let mut h = *pad_seed;
            let mut off = 0;
            while off < payload_len {
                h = sha256_bytes(&h);
                let take = (payload_len - off).min(32);
                if let Some(dst) = payload.get_mut(off..off + take) {
                    dst.copy_from_slice(&h[..take]);
                }
                off += take;
            }
            let is_script_false = payload.split_last().is_none_or(|(&last, rest)| {
                (last == 0 || last == 0x80) && rest.iter().all(|&b| b == 0)
            });
            if is_script_false {
                if let Some(first) = payload.first_mut() {
                    *first = 1;
                }
            }
            s.extend(push(&payload));
        }
        other => return Err(QsbError::Setup(format!("unsupported pad_bytes={other}"))),
    }

    assert_zero_ripemd(&s)?;
    if s.len() > MAX_STANDARD_P2WSH_SCRIPT {
        return Err(QsbError::Setup(format!(
            "tags-h256 script {} B > {MAX_STANDARD_P2WSH_SCRIPT} B",
            s.len()
        )));
    }
    let ops = count_ops(&s)?;
    if ops > MAX_OPS {
        return Err(QsbError::Setup(format!(
            "tags-h256 script {ops} ops > {MAX_OPS}"
        )));
    }
    Ok(s)
}

/// Public data of a pure-SHA-256 `N = 91` vault (`tags-79-h256-turbo`, `tags-85-h256`, or
/// `tags-87-h256`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TagsH256Public {
    pub layout: TagsH256Layout,
    pub coms: Vec<[u8; 32]>,
    pub pubkey: [u8; 33],
    pub pad_seed: [u8; 32],
    pub script: Vec<u8>,
    /// Byte offsets right after each `OP_CODESEPARATOR` (`0` followed by 9 offsets = 10 digests `D_0..D_9`).
    pub code_offsets: [usize; H_GATES + 1],
}

impl TagsH256Public {
    /// Build from 91 unique 32-byte `OP_HASH256` commitments and owner pubkey. Enforces exact
    /// `3,345 B` script size at `PAD_BYTES = 18`, `201` consensus ops, and zero RIPEMD-160/SHA-1/HASH160.
    pub fn for_layout(
        layout: TagsH256Layout,
        coms: Vec<[u8; 32]>,
        pubkey: [u8; 33],
        pad_seed: &[u8; 32],
    ) -> Result<Self, QsbError> {
        let script = build_script(&layout, &pubkey, &coms, pad_seed)?;
        if layout.pad_bytes == PAD_BYTES && script.len() != SCRIPT_BYTES {
            return Err(QsbError::Setup(format!(
                "tags-h256 script {} B != {SCRIPT_BYTES} B",
                script.len()
            )));
        }
        let ops = count_ops(&script)?;
        if ops != SCRIPT_OPS {
            return Err(QsbError::Setup(format!(
                "tags-h256 script {ops} ops != {SCRIPT_OPS}"
            )));
        }
        let seps = separators_after(&script)?;
        if seps.len() != H_GATES {
            return Err(QsbError::Setup(format!(
                "tags-h256 expected {H_GATES} separators, got {}",
                seps.len()
            )));
        }
        let mut code_offsets = [0usize; H_GATES + 1];
        for (i, &off) in seps.iter().enumerate() {
            if let Some(slot) = code_offsets.get_mut(i + 1) {
                *slot = off;
            }
        }
        Ok(Self {
            layout,
            coms,
            pubkey,
            pad_seed: *pad_seed,
            script,
            code_offsets,
        })
    }

    /// The constant script body between the `91` commitment pushes and the trailing `pad_bytes` push.
    pub fn script_body(&self) -> &[u8] {
        let start = 35 + N_POOL * 33;
        let end = self.script.len().saturating_sub(self.layout.pad_bytes);
        self.script.get(start..end).unwrap_or_default()
    }

    /// SHA-256 hash of [`Self::script_body`], for pinning in Lean bytecode certificates.
    pub fn body_sha256(&self) -> [u8; 32] {
        sha256_bytes(self.script_body())
    }

    /// P2WSH `scriptPubKey` (`00 20 <SHA256(script)>`).
    pub fn script_pubkey(&self) -> Vec<u8> {
        p2wsh_script_pubkey(&self.script)
    }

    /// Registry script hash: SHA-256 of the P2WSH `scriptPubKey`, lowercase hex.
    pub fn script_hash(&self) -> String {
        hex::encode(sha256_bytes(&self.script_pubkey()))
    }

    /// Worst-case virtual size of a spend paying `output_scripts` plus a 34-byte `OP_RETURN` nonce output.
    pub fn spend_vsize(&self, output_scripts: &[&[u8]]) -> u64 {
        self.spend_vsize_with(output_scripts, 2 + crate::spend::NONCE_LEN)
    }

    /// Worst-case virtual size of a spend paying `output_scripts` plus a nonce output of `nonce_script_len` bytes.
    pub fn spend_vsize_with(&self, output_scripts: &[&[u8]], nonce_script_len: usize) -> u64 {
        let mut witness = Witness::new();
        // W[0..5]: 3x (Sigma <= OPENING_MAX, B = 33 B) for gates 8, 7, 6
        for _ in 0..3 {
            witness.push([0u8; OPENING_MAX]);
            witness.push([0u8; 33]);
        }
        // W[6]: dummy ""
        witness.push([]);
        // W[7..12]: 6x Sigma <= OPENING_MAX for gates 5..0
        for _ in 0..6 {
            witness.push([0u8; OPENING_MAX]);
        }
        // W[13..21]: T_0..T_8
        for &d in &self.layout.d {
            witness.push(vec![0u8; usize::from(d)]);
        }
        // W[22]: m = 15 (1 byte)
        witness.push([15u8]);
        // W[23..28]: B_5..B_0 (6x 33 B)
        for _ in 0..6 {
            witness.push([0u8; 33]);
        }
        // W[29..32]: A_0..A_3 (4x 33 B)
        for _ in 0..4 {
            witness.push([0u8; 33]);
        }
        // W[33..36]: 4x tag (32 B SHA-256 preimage of OP_HASH256 commitment)
        for _ in 0..G_TAGS {
            witness.push([0u8; 32]);
        }
        // W[37..41]: A_4..A_8 (5x 33 B, m = 5 tag margin)
        for _ in 0..TAG_MARGIN {
            witness.push([0u8; 33]);
        }
        // W[42..50]: 9x witness numbers (max value 94 fits in 1 byte)
        for _ in 0..H_GATES {
            witness.push([1u8]);
        }
        // W[51]: owner_sig (<= 73 B)
        witness.push([0u8; 73]);
        // W[52]: witnessScript (3,345 B)
        witness.push(&self.script);

        let mut output: Vec<TxOut> = output_scripts
            .iter()
            .map(|s| TxOut {
                value: Amount::ZERO,
                script_pubkey: ScriptBuf::from_bytes((*s).to_vec()),
            })
            .collect();
        if nonce_script_len > 0 {
            output.push(TxOut {
                value: Amount::ZERO,
                script_pubkey: ScriptBuf::from_bytes(vec![0u8; nonce_script_len]),
            });
        }
        let tx = Transaction {
            version: Version::TWO,
            lock_time: LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint::null(),
                script_sig: ScriptBuf::new(),
                sequence: Sequence::MAX,
                witness,
            }],
            output,
        };
        u64::try_from(tx.vsize()).unwrap_or(u64::MAX)
    }
}

/// A pure-SHA-256 `N = 91` vault (`tags-79-h256-turbo`, `tags-85-h256`, or `tags-87-h256`) with
/// its secrets (zeroized on drop).
#[derive(ZeroizeOnDrop)]
pub struct TagsH256Lock {
    #[zeroize(skip)]
    public: TagsH256Public,
    owner_sk: Zeroizing<[u8; 32]>,
    scalars: Zeroizing<Vec<U256>>,
}

impl std::fmt::Debug for TagsH256Lock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TagsH256Lock")
            .field("public", &self.public)
            .finish_non_exhaustive()
    }
}

/// A verified `TagsH256` spend solution (9 openings, 9 signs, 4 tags, 9 witness numbers, and exact `mu`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TagsH256Solution {
    pub entries: [usize; H_GATES],
    pub signs: [i8; H_GATES],
    pub tags: [usize; G_TAGS],
    pub w_nums: [usize; H_GATES],
    pub mu: u32,
}

impl TagsH256Lock {
    /// Derive vault `index` of `kind` (`Tags79H256Turbo`, `Tags85H256`, or `Tags87H256`) from SLIP-21 root.
    pub fn derive(
        slip21: &[u8; 32],
        network: Network,
        kind: LockKind,
        index: u32,
    ) -> Result<Self, QsbError> {
        let layout = match kind {
            LockKind::Tags79H256Turbo => TagsH256Layout::turbo_79(),
            LockKind::Tags85H256 => TagsH256Layout::prod_85(),
            LockKind::Tags87H256 => TagsH256Layout::prod_87(),
            _ => {
                return Err(QsbError::Setup(format!(
                    "{kind} is not a zero-RIPEMD OP_HASH256 lock kind"
                )))
            }
        };
        let key = derive::vault_key(slip21, network, kind, index)?;
        Self::from_key(&key, layout)
    }

    /// Derive production `tags-79-h256-turbo` (`W1a`, `mu_cap = 1`) vault `index` from SLIP-21 root.
    pub fn derive_turbo_79(
        slip21: &[u8; 32],
        network: Network,
        index: u32,
    ) -> Result<Self, QsbError> {
        Self::derive(slip21, network, LockKind::Tags79H256Turbo, index)
    }

    /// Derive production `tags-85-h256` (`W2-Opt9`, `mu_cap = 4`) vault `index` from SLIP-21 root.
    pub fn derive_85(slip21: &[u8; 32], network: Network, index: u32) -> Result<Self, QsbError> {
        Self::derive(slip21, network, LockKind::Tags85H256, index)
    }

    /// Derive production `tags-87-h256` (`W1a`, `mu_cap = 1`) vault `index` from SLIP-21 root.
    pub fn derive_87(slip21: &[u8; 32], network: Network, index: u32) -> Result<Self, QsbError> {
        Self::derive(slip21, network, LockKind::Tags87H256, index)
    }

    /// Derive a `TagsH256Lock` deterministically from a per-vault `VaultKey` and `layout`.
    pub fn from_key(key: &VaultKey, layout: TagsH256Layout) -> Result<Self, QsbError> {
        if !matches!(layout.sighash_type, SIGHASH_ALL | SIGHASH_ALL_ANYONECANPAY) {
            return Err(QsbError::Setup(format!(
                "tags-h256 unsupported sighash_type=0x{:02x} (expected 0x01 or 0x81)",
                layout.sighash_type
            )));
        }
        let mut sk_msg = Zeroizing::new([0u8; 40]);
        sk_msg[..32].copy_from_slice(&key.0);
        sk_msg[32..].copy_from_slice(b"owner_sk");
        let owner_sk = Zeroizing::new(sha256_bytes(&*sk_msg));
        let owner_u = Zeroizing::new(U256::from_be_bytes(&owner_sk).reduce());
        let owner_pubkey = ec::mul_g(&owner_u)?;

        let mut pad_msg = Zeroizing::new([0u8; 40]);
        pad_msg[..32].copy_from_slice(&key.0);
        pad_msg[32..].copy_from_slice(b"pad_seed");
        let pad_seed = sha256_bytes(&*pad_msg);

        let scalars = derive_scalars(&key.0, layout.kind_label.as_bytes())?;

        let coms: Vec<[u8; 32]> = scalars
            .iter()
            .map(|s| {
                let mut sig = Zeroizing::new([0u8; ec::DER_MAX]);
                let n = ec::der_into(&R, s, layout.sighash_type, &mut sig);
                hash256_bytes(sig.get(..n).unwrap_or_default())
            })
            .collect();

        let public = TagsH256Public::for_layout(layout, coms, owner_pubkey, &pad_seed)?;
        Ok(Self {
            public,
            owner_sk,
            scalars,
        })
    }

    /// Public script, 91 commitments, and layout.
    pub fn public(&self) -> &TagsH256Public {
        &self.public
    }

    /// Borrow the 91 secret scalars directly (zero copy).
    pub fn scalars(&self) -> &[U256] {
        &self.scalars
    }

    /// The P2WSH output a funding may pay, checked independently of `build_script` by rebuilding the
    /// script via [`crate::proven::tags_h256_script`] and verifying byte-for-byte equality with
    /// `self.public.script`.
    pub fn proven_script_pubkey(&self) -> Result<[u8; 34], QsbError> {
        let rebuilt = crate::proven::tags_h256_script(
            self.public.layout.schedule,
            &self.public.coms,
            &self.public.pubkey,
            &self.public.layout.d,
            self.public.layout.pad_bytes,
            &self.public.pad_seed,
        )?;
        if rebuilt != self.public.script {
            return Err(QsbError::Setup(
                "tags-h256 witness script does not match its proven script".into(),
            ));
        }
        Ok(crate::proven::p2wsh(&rebuilt))
    }

    /// Compute the 10 BIP-143 digests `D_0 .. D_9` for `tx` input `input_idx`.
    pub fn digests(
        &self,
        tx: &Transaction,
        input_idx: usize,
        amount: u64,
    ) -> Result<[[u8; 32]; H_GATES + 1], QsbError> {
        let mut d = [[0u8; 32]; H_GATES + 1];
        for (i, slot) in d.iter_mut().enumerate() {
            let off = self.public.code_offsets[i];
            let code = self.public.script.get(off..).unwrap_or_default();
            *slot = bip143_digest(
                tx,
                input_idx,
                code,
                amount,
                u32::from(self.public.layout.sighash_type),
            )?;
        }
        Ok(d)
    }

    /// Check whether `tx` + `input_idx` + `amount` satisfies all 9 star gates, distinctness,
    /// `layout.schedule`, `1 <= mu <= layout.mu_cap`, and non-infinity predicate items.
    pub fn match_tx(
        &self,
        tx: &Transaction,
        input_idx: usize,
        amount: u64,
    ) -> Result<Option<TagsH256Solution>, QsbError> {
        let digs = self.digests(tx, input_idx, amount)?;
        let z_hub = &digs[H_GATES];
        let mut bounds_arr = [(U256::ZERO, U256::ZERO); H_GATES];
        for (i, slot) in bounds_arr.iter_mut().enumerate() {
            *slot = bounds(self.public.layout.d[i])?;
        }
        let tbl = Zeroizing::new(signed_table(&self.scalars));
        let mut entries = [0usize; H_GATES];
        let mut signs = [0i8; H_GATES];
        let mut seen = 0u128;
        for (g, (entry_slot, sign_slot)) in entries.iter_mut().zip(signs.iter_mut()).enumerate() {
            let dist = predicate::distance(z_hub, &digs[g]);
            let Some(id) = lookup(&tbl, &dist, &bounds_arr[g].0, &bounds_arr[g].1) else {
                return Ok(None);
            };
            let (ent, sgn) = id_parts(id);
            if (seen >> ent) & 1 != 0 {
                return Ok(None);
            }
            seen |= 1u128 << ent;
            *entry_slot = ent;
            *sign_slot = sgn;
        }
        let sched = self.public.layout.schedule;
        let Some((tags, w_nums)) = eval_schedule(sched, &entries) else {
            return Ok(None);
        };
        let cap = self.public.layout.mu_cap;
        let mu = arrangements_cap(sched, &entries, &tags, cap.saturating_add(1));
        if mu == 0 || mu > cap {
            return Ok(None);
        }
        let sh = self.public.layout.sighash_type;
        for ((z_gate, &entry), &sign) in digs.iter().zip(&entries).zip(&signs) {
            if predicate::items_sighash(z_hub, z_gate, &self.scalars[entry], sign, sh)?.is_none() {
                return Ok(None);
            }
        }
        Ok(Some(TagsH256Solution {
            entries,
            signs,
            tags,
            w_nums,
            mu,
        }))
    }

    /// Trustless candidate verifier alias for [`TagsH256Lock::match_tx`].
    pub fn verify_tx(
        &self,
        tx: &Transaction,
        input_idx: usize,
        amount: u64,
    ) -> Result<Option<TagsH256Solution>, QsbError> {
        self.match_tx(tx, input_idx, amount)
    }

    /// Assemble the 53-item P2WSH witness for `tx` input `input_idx` (works for both `0x01`
    /// single-input / TRUC v3 spends and `0x81` multi-input consolidation). All secret temporaries
    /// (`sigmas`, `tag_bytes`, `owner_u`) are zeroized on drop.
    pub fn assemble_witness(
        &self,
        tx: &Transaction,
        input_idx: usize,
        amount: u64,
        sol: &TagsH256Solution,
    ) -> Result<Witness, QsbError> {
        let (w_nums, tags, mu) = check_disclosure(&self.public.layout, &sol.entries)
            .map_err(|e| QsbError::Solution(e.to_string()))?;
        if tags != sol.tags || w_nums != sol.w_nums || mu != sol.mu {
            return Err(QsbError::Solution(
                "tags-h256 solution tags/numbers/mu do not match schedule".into(),
            ));
        }

        let digs = self.digests(tx, input_idx, amount)?;
        let z_hub = &digs[H_GATES];
        let sh = self.public.layout.sighash_type;

        let mut sigmas: Vec<Zeroizing<Vec<u8>>> = Vec::with_capacity(H_GATES);
        let mut ts: Vec<Vec<u8>> = Vec::with_capacity(H_GATES);
        let mut a_keys: Vec<[u8; 33]> = Vec::with_capacity(H_GATES);
        let mut b_keys: Vec<[u8; 33]> = Vec::with_capacity(H_GATES);

        for (i, &z_gate) in digs.iter().take(H_GATES).enumerate() {
            let s = self
                .scalars
                .get(sol.entries[i])
                .ok_or_else(|| QsbError::Solution("tags-h256 entry out of range".into()))?;
            let e = sol.signs[i];
            let mut sigma_buf = Zeroizing::new([0u8; ec::DER_MAX]);
            let sigma_len = ec::der_into(&R, s, sh, &mut sigma_buf);
            let sigma = Zeroizing::new(sigma_buf.get(..sigma_len).unwrap_or_default().to_vec());
            let (t_sig, a_pk, b_pk) = predicate::items_sighash(z_hub, &z_gate, s, e, sh)?
                .ok_or_else(|| QsbError::Solution("point at infinity".into()))?;
            if t_sig.len() != usize::from(self.public.layout.d[i]) {
                return Err(QsbError::Solution(format!(
                    "gate {i}: |T|={} != {}",
                    t_sig.len(),
                    self.public.layout.d[i]
                )));
            }
            sigmas.push(sigma);
            ts.push(t_sig);
            a_keys.push(a_pk);
            b_keys.push(b_pk);
        }

        let mut tag_bytes: Vec<Zeroizing<[u8; 32]>> = Vec::with_capacity(G_TAGS);
        for &t_idx in &tags {
            let s = self
                .scalars
                .get(t_idx)
                .ok_or_else(|| QsbError::Solution("tags-h256 tag out of range".into()))?;
            let mut sigma_t = Zeroizing::new([0u8; ec::DER_MAX]);
            let n = ec::der_into(&R, s, sh, &mut sigma_t);
            tag_bytes.push(Zeroizing::new(sha256_bytes(
                sigma_t.get(..n).unwrap_or_default(),
            )));
        }

        // Owner signature is always SIGHASH_ALL (0x01) over full witnessScript.
        let owner_z = bip143_digest(
            tx,
            input_idx,
            &self.public.script,
            amount,
            u32::from(SIGHASH_ALL),
        )?;
        let owner_u = Zeroizing::new(U256::from_be_bytes(&self.owner_sk).reduce());
        let owner_sig = ec::sign(&owner_u, &owner_z)?;

        let mut w = Witness::new();
        // W[0..5]: (Sigma_8, B_8), (Sigma_7, B_7), (Sigma_6, B_6)
        w.push(&*sigmas[8]);
        w.push(b_keys[8]);
        w.push(&*sigmas[7]);
        w.push(b_keys[7]);
        w.push(&*sigmas[6]);
        w.push(b_keys[6]);
        // W[6]: dummy ""
        w.push([]);
        // W[7..12]: Sigma_5..Sigma_0
        for i in (0..6).rev() {
            w.push(&*sigmas[i]);
        }
        // W[13..21]: T_0..T_8
        for t in &ts {
            w.push(t);
        }
        // W[22]: m = 15
        w.push(encode_num(15));
        // W[23..28]: B_5..B_0
        for i in (0..6).rev() {
            w.push(b_keys[i]);
        }
        // W[29..32]: A_0..A_3
        for a in &a_keys[..4] {
            w.push(a);
        }
        // W[33..36]: tag_3..tag_0 (32-byte SHA-256 preimages with m = 5 margin below pool)
        for j in (0..G_TAGS).rev() {
            w.push(*tag_bytes[j]);
        }
        // W[37..41]: A_4..A_8 (5 pubkeys = m = 5)
        for a in &a_keys[4..] {
            w.push(a);
        }
        // W[42..50]: witness numbers Idx(8)..Idx(0)
        for i in (0..H_GATES).rev() {
            w.push(encode_num(i64::try_from(w_nums[i]).unwrap_or(0)));
        }
        // W[51]: owner_sig
        w.push(&owner_sig);
        // W[52]: witnessScript
        w.push(&self.public.script);

        Ok(w)
    }

    /// Assemble a single-input spend transaction and pass it through the consensus + standardness
    /// gate ([`crate::gate::verify_tags_h256_as`]) before returning it.
    pub fn assemble_as(
        &self,
        tx: &Transaction,
        funding: &Funding,
        sol: &TagsH256Solution,
        mode: SpendMode,
    ) -> Result<Transaction, QsbError> {
        let mut signed = tx.clone();
        let witness = self.assemble_witness(&signed, 0, funding.amount(), sol)?;
        let input = signed
            .input
            .first_mut()
            .ok_or_else(|| QsbError::Shape("no input".into()))?;
        input.witness = witness;
        crate::gate::verify_tags_h256_as(&self.public, funding, &signed, mode)?;
        Ok(signed)
    }

    /// Assemble a `fresh` single-input spend and pass it through the gate.
    pub fn assemble(
        &self,
        tx: &Transaction,
        funding: &Funding,
        sol: &TagsH256Solution,
    ) -> Result<Transaction, QsbError> {
        self.assemble_as(tx, funding, sol, SpendMode::Fresh)
    }
}

// ================================================================================================
// Native Search (Mode-5 `nLockTime` & `0x81` `nSequence` consolidation)
// ================================================================================================

/// Mode of the 4-byte hot-loop grind for `TagsH256Lock`.
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GrindSlot {
    /// Mode-5 `two-level`: `nLockTime` at `pre.len() - 8`, 32-byte `OP_RETURN` epoch salt mutated per epoch.
    Mode5LockTime,
    /// `0x81` (`SIGHASH_ALL | ANYONECANPAY`): `nSequence_j = 0x8000_0000 | k` at `pre.len() - 44`, zero `OP_RETURN`.
    AnyoneCanPaySequence,
}

/// Result of a `TagsH256Lock` search.
#[derive(Debug, Clone)]
pub struct TagsH256Found {
    pub tx: Transaction,
    pub k: u64,
    pub sol: TagsH256Solution,
}

/// Resumable multi-epoch options for [`grind_with_options`].
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GrindH256Options {
    /// First epoch index to search (`0` for a fresh grind; increment to resume).
    pub start_epoch: u64,
    /// Maximum number of epochs to search (`>= 1`).
    pub max_epochs: u64,
    /// Optional safe past block height (`< 500_000_000`) allowing zero-`OP_RETURN` `0x81`
    /// grinds to iterate across epochs `1..=max_safe_locktime`.
    pub max_safe_locktime: Option<u32>,
}

#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
impl Default for GrindH256Options {
    fn default() -> Self {
        Self {
            start_epoch: 0,
            max_epochs: 1024,
            max_safe_locktime: None,
        }
    }
}

/// Multi-threaded Mode-5 (`nLockTime` at `pre.len() - 8`) or `0x81` (`nSequence` at `pre.len() - 44`)
/// grinder for `TagsH256Lock`. Returns the deterministic lowest-`k` solution across threads.
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
#[allow(
    clippy::too_many_arguments,
    reason = "delegates to grind_with_options with safe defaults"
)]
pub fn grind(
    lock: &TagsH256Lock,
    base_tx: &Transaction,
    input_idx: usize,
    amount: u64,
    search_seed: &[u8; 32],
    slot_mode: GrindSlot,
    control: &crate::search::Control,
    threads: usize,
) -> Result<TagsH256Found, QsbError> {
    let max_epochs = match slot_mode {
        GrindSlot::Mode5LockTime => 1024u64,
        GrindSlot::AnyoneCanPaySequence => {
            if crate::spend::has_trailing_op_return_salt(base_tx) {
                1024u64
            } else {
                1u64
            }
        }
    };
    grind_with_options(
        lock,
        base_tx,
        input_idx,
        amount,
        search_seed,
        slot_mode,
        GrindH256Options {
            start_epoch: 0,
            max_epochs,
            max_safe_locktime: None,
        },
        control,
        threads,
    )
}

/// Resumable multi-epoch grinder for `TagsH256Lock` (`tags-79-h256-turbo` at `EpochWidth::Bits20`,
/// `tags-85-h256` and `tags-87-h256` at `EpochWidth::Bits28`), supporting both `W1a` (`mu_cap = 1`)
/// and `W2-Opt9` (`mu_cap = 4`), returning the deterministic lowest-`k` solution across threads.
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
#[allow(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "multi-threaded hot-loop grinder keeps per-epoch state and single-bank verification inline"
)]
pub fn grind_with_options(
    lock: &TagsH256Lock,
    base_tx: &Transaction,
    input_idx: usize,
    amount: u64,
    search_seed: &[u8; 32],
    slot_mode: GrindSlot,
    opts: GrindH256Options,
    control: &crate::search::Control,
    threads: usize,
) -> Result<TagsH256Found, QsbError> {
    use crate::fast::Fast4;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::Mutex;

    let layout = &lock.public.layout;
    if input_idx >= base_tx.input.len() {
        return Err(QsbError::Shape("input_idx out of bounds".into()));
    }
    if opts.max_epochs == 0 {
        return Err(QsbError::Search("max_epochs must be at least 1".into()));
    }
    let has_salt = crate::spend::has_trailing_op_return_salt(base_tx);
    match slot_mode {
        GrindSlot::Mode5LockTime => {
            if layout.sighash_type != SIGHASH_ALL {
                return Err(QsbError::Shape(format!(
                    "Mode5LockTime requires SIGHASH_ALL (0x01), got 0x{:02x}: \
                     use AnyoneCanPaySequence for 0x81",
                    layout.sighash_type
                )));
            }
            if !base_tx.input.iter().all(|i| i.sequence == Sequence::MAX) {
                return Err(QsbError::Shape(
                    "Mode5LockTime requires all inputs to have Sequence::MAX (0xffffffff) \
                     so masked nLockTime never activates a timelock"
                        .into(),
                ));
            }
            if !has_salt {
                return Err(QsbError::Shape(
                    "Mode5LockTime requires a trailing 0-sat 34-byte OP_RETURN <32 B> output"
                        .into(),
                ));
            }
        }
        GrindSlot::AnyoneCanPaySequence => {
            if layout.sighash_type != SIGHASH_ALL_ANYONECANPAY {
                return Err(QsbError::Shape(format!(
                    "AnyoneCanPaySequence requires SIGHASH_ALL|ANYONECANPAY (0x81), got 0x{:02x}",
                    layout.sighash_type
                )));
            }
            if base_tx.lock_time != LockTime::ZERO {
                return Err(QsbError::Shape(
                    "AnyoneCanPaySequence requires base_tx.lock_time == LockTime::ZERO so non-final nSequence never activates a timelock"
                        .into(),
                ));
            }
            if let Some(cap) = opts.max_safe_locktime {
                if cap >= 500_000_000 {
                    return Err(QsbError::Shape(
                        "max_safe_locktime must be a past block height (< 500_000_000)".into(),
                    ));
                }
            }
        }
    }

    let mode5_width = layout.epoch_width();
    let epoch_shift: u32 = match slot_mode {
        GrindSlot::Mode5LockTime => u32::from(mode5_width.bits()),
        GrindSlot::AnyoneCanPaySequence if has_salt => u32::from(mode5_width.bits()),
        GrindSlot::AnyoneCanPaySequence => 31u32,
    };
    let end_epoch = opts
        .start_epoch
        .checked_add(opts.max_epochs)
        .ok_or_else(|| QsbError::Search("start_epoch + max_epochs overflows u64".into()))?;
    if end_epoch - 1 > (u64::MAX >> epoch_shift) {
        return Err(QsbError::Search(format!(
            "epoch range {}..{end_epoch} overflows u64 index with {epoch_shift}-bit shift",
            opts.start_epoch
        )));
    }

    let table = Zeroizing::new(signed_table(&lock.scalars));
    let mut filter_keys = Zeroizing::new(Vec::with_capacity(table.len()));
    for (k, _) in table.iter() {
        filter_keys.push(*k);
    }

    let mut bounds_arr = [(U256::ZERO, U256::ZERO); H_GATES];
    for (i, slot) in bounds_arr.iter_mut().enumerate() {
        *slot = bounds(layout.d[i])?;
    }
    let tight_g = layout.tight_gate();
    let second_g = layout.second_gate();
    let (tight_a, tight_l) = bounds_arr[tight_g];
    let tight_win = crate::job::Window {
        floor: tight_a,
        bound: tight_l,
    };
    let first_filter = crate::fast::Filter::new(&filter_keys, &[tight_win]);
    let stage2 = crate::fast::Stage2::new(&filter_keys);
    let rad0 = crate::fast::Stage2::rad_of(&tight_win);
    let rad1 = second_g.map(|sg| {
        crate::fast::Stage2::rad_of(&crate::job::Window {
            floor: bounds_arr[sg].0,
            bound: bounds_arr[sg].1,
        })
    });

    let sched = layout.schedule;
    let mu_cap = layout.mu_cap;
    let threads = threads.max(1);
    let sh = layout.sighash_type;
    for epoch in opts.start_epoch..end_epoch {
        if control.is_cancelled() {
            return Err(QsbError::Search("cancelled".into()));
        }
        let mut tx_ep = base_tx.clone();
        let (xor_mask, or_mask, slot_from_end, epoch_limit) = match slot_mode {
            GrindSlot::Mode5LockTime => {
                let salt = crate::spend::epoch_salt(search_seed, epoch);
                let last_out = tx_ep
                    .output
                    .last_mut()
                    .ok_or_else(|| QsbError::Shape("no OP_RETURN output".into()))?;
                let mut spk = Vec::with_capacity(34);
                spk.push(0x6a);
                spk.push(32);
                spk.extend_from_slice(&salt);
                last_out.script_pubkey = ScriptBuf::from_bytes(spk);
                tx_ep.lock_time = LockTime::ZERO;
                (
                    crate::spend::epoch_mask(search_seed, epoch),
                    0u32,
                    8usize,
                    mode5_width.tries(),
                )
            }
            GrindSlot::AnyoneCanPaySequence => {
                let limit = if has_salt {
                    let salt = crate::spend::epoch_salt(search_seed, epoch);
                    if let Some(last_out) = tx_ep.output.last_mut() {
                        let mut spk = Vec::with_capacity(34);
                        spk.push(0x6a);
                        spk.push(32);
                        spk.extend_from_slice(&salt);
                        last_out.script_pubkey = ScriptBuf::from_bytes(spk);
                    }
                    mode5_width.tries()
                } else {
                    if epoch > 0 {
                        if let Some(cap) = opts.max_safe_locktime {
                            if epoch <= u64::from(cap) {
                                tx_ep.lock_time =
                                    LockTime::from_consensus(u32::try_from(epoch).unwrap_or(0));
                            } else {
                                break;
                            }
                        } else {
                            break;
                        }
                    }
                    1u64 << 31
                };
                let inp = tx_ep
                    .input
                    .get_mut(input_idx)
                    .ok_or_else(|| QsbError::Shape("input_idx out of bounds".into()))?;
                inp.sequence = Sequence(0x8000_0000);
                let mask = crate::spend::epoch_mask(search_seed, epoch) & 0x7fff_ffff;
                (mask, 0x8000_0000u32, 44usize, limit)
            }
        };

        let mut fasts: Vec<Fast4> = Vec::with_capacity(H_GATES + 1);
        for &off in &lock.public.code_offsets {
            let code = lock.public.script.get(off..).unwrap_or_default();
            let pre = crate::tx::bip143_preimage(&tx_ep, input_idx, code, amount, u32::from(sh))?;
            let f4 = Fast4::from_preimage(&pre, pre.len() - slot_from_end)
                .ok_or_else(|| QsbError::Setup("Fast4 build failed".into()))?;
            fasts.push(f4);
        }

        let best_k = AtomicU64::new(u64::MAX);
        let winner: Mutex<Option<(u64, u32, TagsH256Solution)>> = Mutex::new(None);
        let chunk_size = (1u64 << 18).min(epoch_limit).max(1);
        let next_chunk = AtomicU64::new(0);

        std::thread::scope(|scope| {
            for _ in 0..threads {
                let fasts_ref = &fasts;
                let filter_ref = &first_filter;
                let stage2_ref = stage2.as_ref().map(|s| (s, rad0));
                let sec_gate_ref = second_g.zip(rad1).map(|(sg, r)| (&fasts[sg], r));
                let tbl_ref = &table;
                let best_k_ref = &best_k;
                let win_ref = &winner;
                let next_ref = &next_chunk;

                scope.spawn(move || {
                    while !control.is_cancelled() {
                        let a = loop {
                            let cur = next_ref.load(Ordering::Relaxed);
                            let limit = epoch_limit.min(best_k_ref.load(Ordering::Relaxed));
                            if cur >= limit {
                                break None;
                            }
                            let end = cur.saturating_add(chunk_size).min(epoch_limit);
                            if next_ref
                                .compare_exchange_weak(
                                    cur,
                                    end,
                                    Ordering::Relaxed,
                                    Ordering::Relaxed,
                                )
                                .is_ok()
                            {
                                break Some(cur);
                            }
                        };
                        let Some(a) = a else {
                            break;
                        };
                        let b = a
                            .saturating_add(chunk_size)
                            .min(epoch_limit)
                            .min(best_k_ref.load(Ordering::Relaxed));
                        if a >= b {
                            break;
                        }
                        let scanned = Fast4::scan_pair(
                            &fasts_ref[tight_g],
                            &fasts_ref[H_GATES],
                            filter_ref,
                            stage2_ref,
                            sec_gate_ref,
                            xor_mask,
                            or_mask,
                            a,
                            b,
                            best_k_ref,
                            |k, val_le, z_tight, z_hub| {
                                let d_tight = predicate::distance(&z_hub, &z_tight);
                                let Some(tid) = lookup(tbl_ref, &d_tight, &tight_a, &tight_l)
                                else {
                                    return false;
                                };

                                let mut entries = [0usize; H_GATES];
                                let mut signs = [0i8; H_GATES];
                                let mut z_gates = [[0u8; 32]; H_GATES];
                                let (te, ts) = id_parts(tid);
                                entries[tight_g] = te;
                                signs[tight_g] = ts;
                                z_gates[tight_g] = z_tight;
                                let mut seen_mask = 1u128 << te;

                                if let Some(sg) = second_g {
                                    let z_sec = fasts_ref[sg].digest_one(val_le);
                                    let d_sec = predicate::distance(&z_hub, &z_sec);
                                    let (sa, sl) = bounds_arr[sg];
                                    let Some(sid) = lookup(tbl_ref, &d_sec, &sa, &sl) else {
                                        return false;
                                    };
                                    let (se, ss) = id_parts(sid);
                                    if (seen_mask >> se) & 1 != 0 {
                                        return false;
                                    }
                                    seen_mask |= 1u128 << se;
                                    entries[sg] = se;
                                    signs[sg] = ss;
                                    z_gates[sg] = z_sec;
                                }

                                for (g, ((entry_slot, sign_slot), z_slot)) in entries
                                    .iter_mut()
                                    .zip(signs.iter_mut())
                                    .zip(z_gates.iter_mut())
                                    .enumerate()
                                {
                                    if g == tight_g || Some(g) == second_g {
                                        continue;
                                    }
                                    let zg = fasts_ref[g].digest_one(val_le);
                                    let dist = predicate::distance(&z_hub, &zg);
                                    let Some(id) =
                                        lookup(tbl_ref, &dist, &bounds_arr[g].0, &bounds_arr[g].1)
                                    else {
                                        return false;
                                    };
                                    let (ent, sgn) = id_parts(id);
                                    if (seen_mask >> ent) & 1 != 0 {
                                        return false;
                                    }
                                    seen_mask |= 1u128 << ent;
                                    *entry_slot = ent;
                                    *sign_slot = sgn;
                                    *z_slot = zg;
                                }

                                let Some((tags, w_nums)) = eval_schedule(sched, &entries) else {
                                    return false;
                                };
                                let mu = arrangements_cap(
                                    sched,
                                    &entries,
                                    &tags,
                                    mu_cap.saturating_add(1),
                                );
                                if mu == 0 || mu > mu_cap {
                                    return false;
                                }
                                for ((z_gate, &entry), &sign) in
                                    z_gates.iter().zip(&entries).zip(&signs)
                                {
                                    if predicate::items_sighash(
                                        &z_hub,
                                        z_gate,
                                        &lock.scalars[entry],
                                        sign,
                                        sh,
                                    )
                                    .ok()
                                    .flatten()
                                    .is_none()
                                    {
                                        return false;
                                    }
                                }
                                best_k_ref.fetch_min(k, Ordering::Relaxed);
                                let nonce_u32 = u32::from_le_bytes(val_le);
                                if let Ok(mut guard) = win_ref.lock() {
                                    let k_global = (epoch << epoch_shift) | k;
                                    let replace = guard
                                        .as_ref()
                                        .is_none_or(|(win_k, _, _)| k_global < *win_k);
                                    if replace {
                                        *guard = Some((
                                            k_global,
                                            nonce_u32,
                                            TagsH256Solution {
                                                entries,
                                                signs,
                                                tags,
                                                w_nums,
                                                mu,
                                            },
                                        ));
                                    }
                                }
                                true
                            },
                        );
                        control.add_done(scanned);
                    }
                });
            }
        });

        if control.is_cancelled() {
            return Err(QsbError::Search("cancelled".into()));
        }
        if let Some((k_global, nonce_u32, sol)) = winner.into_inner().ok().flatten() {
            match slot_mode {
                GrindSlot::Mode5LockTime => {
                    tx_ep.lock_time = LockTime::from_consensus(nonce_u32);
                }
                GrindSlot::AnyoneCanPaySequence => {
                    if let Some(inp) = tx_ep.input.get_mut(input_idx) {
                        inp.sequence = Sequence(nonce_u32);
                    }
                }
            }
            return Ok(TagsH256Found {
                tx: tx_ep,
                k: k_global,
                sol,
            });
        }
    }
    Err(QsbError::Search("exhausted epochs".into()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gate::{tags_h256_discloses_picks, verify_tags_h256_as};
    use crate::interp::{verify_input, Flags};
    use crate::kind::Family;
    use crate::spend::{EpochWidth, Funding, SpendTemplate};

    fn dummy_funding(spk: Vec<u8>, amount: u64, tag: u8) -> Funding {
        let fund_tx = Transaction {
            version: Version::TWO,
            lock_time: LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint::null(),
                script_sig: ScriptBuf::from_bytes(vec![tag, 9, 1, 4]),
                sequence: Sequence::MAX,
                witness: Witness::new(),
            }],
            output: vec![TxOut {
                value: Amount::from_sat(amount),
                script_pubkey: ScriptBuf::from_bytes(spk),
            }],
        };
        Funding::from_tx(&fund_tx, 0).unwrap()
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    fn verify_core26(tx: &Transaction, input_idx: usize, spk: &[u8], amount: u64) {
        verify_input(tx, input_idx, spk, amount, Flags::STANDARD)
            .expect("interp(STANDARD) must accept");
        let raw = bitcoin::consensus::encode::serialize(tx);
        bitcoinconsensus::verify_with_flags(
            spk,
            amount,
            &raw,
            None,
            input_idx,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .expect("bitcoinconsensus Core 26.0 must accept");
    }

    /// Independent brute-force `9! = 362,880` permutation counter using [`eval_schedule`] directly
    /// (Heap's algorithm), zero shared code with [`arrangements_cap`].
    fn brute_force_arrangements(
        schedule: TagSchedule,
        entries: &[usize; H_GATES],
        tags: &[usize; G_TAGS],
    ) -> u32 {
        let mut target_mask = 0u128;
        for &t in tags {
            target_mask |= 1u128 << t;
        }
        if target_mask.count_ones() != 4 {
            return 0;
        }
        let mut p = *entries;
        let mut c = [0usize; H_GATES];
        let mut count = 0u32;

        let mut check = |perm: &[usize; H_GATES]| {
            if let Some((t, _)) = eval_schedule(schedule, perm) {
                let mut m = 0u128;
                for &x in &t {
                    m |= 1u128 << x;
                }
                if m == target_mask {
                    count += 1;
                }
            }
        };

        check(&p);
        let mut i = 0usize;
        while i < H_GATES {
            if c[i] < i {
                if i.is_multiple_of(2) {
                    p.swap(0, i);
                } else {
                    p.swap(c[i], i);
                }
                check(&p);
                c[i] += 1;
                i = 0;
            } else {
                c[i] = 0;
                i += 1;
            }
        }
        count
    }

    #[test]
    fn arrangements_cap_matches_brute_force_for_w1a_and_w2_opt9() {
        for (schedule, seed) in [
            (TagSchedule::W1a, 0x91A0_5EED_CAFE_BABEu64),
            (TagSchedule::W2Opt9, 0x91B0_5EED_DEAD_BEEFu64),
        ] {
            let mut rng_state = seed;
            let mut next_u64 = || -> u64 {
                rng_state = rng_state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                rng_state
            };

            let mut valid_checked = 0usize;
            let mut saw_mu1 = 0usize;
            let mut saw_mu2_4 = 0usize;
            let mut saw_mu_gt4 = 0usize;

            while valid_checked < 120 {
                let mut pool: [usize; N_POOL] = core::array::from_fn(|i| i);
                for j in 0..H_GATES {
                    let span = (N_POOL - j) as u64;
                    let k = j + usize::try_from(next_u64() % span).unwrap();
                    pool.swap(j, k);
                }
                let entries: [usize; H_GATES] = pool[..H_GATES].try_into().unwrap();
                let Some((tags, w_nums)) = eval_schedule(schedule, &entries) else {
                    continue;
                };
                let (rec_entries, rec_tags) =
                    entries_of(schedule, &w_nums).expect("entries_of must invert");
                assert_eq!(rec_entries, entries);
                assert_eq!(rec_tags, tags);

                let exact = brute_force_arrangements(schedule, &entries, &tags);
                assert!(
                    exact >= 1,
                    "{schedule:?}: valid draw must have >= 1 arrangement"
                );
                assert_eq!(
                    arrangements_cap(schedule, &entries, &tags, u32::MAX),
                    exact,
                    "{schedule:?} exact mismatch"
                );
                assert_eq!(arrangements_cap(schedule, &entries, &tags, 2), exact.min(2));
                assert_eq!(arrangements_cap(schedule, &entries, &tags, 5), exact.min(5));
                assert_eq!(arrangements_cap(schedule, &entries, &tags, 1), 1);
                assert_eq!(arrangements_cap(schedule, &entries, &tags, 0), 0);

                if exact == 1 {
                    saw_mu1 += 1;
                } else if exact <= 4 {
                    saw_mu2_4 += 1;
                } else {
                    saw_mu_gt4 += 1;
                }
                valid_checked += 1;
            }
            assert!(
                saw_mu1 > 10,
                "{schedule:?}: expected mu=1 draws, got {saw_mu1}"
            );
            assert!(
                saw_mu2_4 > 15,
                "{schedule:?}: expected mu in 2..=4 draws, got {saw_mu2_4}"
            );
            assert!(
                saw_mu_gt4 > 5,
                "{schedule:?}: expected mu>4 draws, got {saw_mu_gt4}"
            );
        }
    }

    #[test]
    fn scripts_size_ops_dual52_both_sighashes_and_constant_bodies() {
        let p2wpkh = [0x00u8, 0x14]
            .into_iter()
            .chain([0x22; 20])
            .collect::<Vec<_>>();
        for (name, layout) in [
            ("tags-79-h256-turbo (W1a)", TagsH256Layout::turbo_79()),
            ("tags-85-h256 (W2-Opt9)", TagsH256Layout::prod_85()),
            ("tags-87-h256 (W1a)", TagsH256Layout::prod_87()),
            (
                "tags-85-h256-test (W2-Opt9)",
                TagsH256Layout::test_85_layout(),
            ),
            ("tags-87-h256-test (W1a)", TagsH256Layout::test_layout()),
        ] {
            let lock_a = TagsH256Lock::from_key(&VaultKey([0x11; 32]), layout.clone()).unwrap();
            let lock_b = TagsH256Lock::from_key(&VaultKey([0x22; 32]), layout.clone()).unwrap();
            let p = lock_a.public();
            assert_eq!(p.script.len(), SCRIPT_BYTES, "{name} must be 3,345 B");
            assert_eq!(count_ops(&p.script).unwrap(), SCRIPT_OPS, "{name} 201 ops");
            assert_eq!(
                p.script_body().len(),
                BODY_BYTES,
                "{name} body must be 289 B"
            );
            assert_zero_ripemd(&p.script).unwrap();
            assert_eq!(
                p.script_body(),
                lock_b.public().script_body(),
                "{name} body must be key-independent"
            );
            // Proven script rebuild must match byte-for-byte.
            assert_eq!(
                lock_a.proven_script_pubkey().unwrap().as_slice(),
                p.script_pubkey().as_slice(),
                "{name} proven_script_pubkey mismatch"
            );

            // Verify exact Dual-52 alignment (D_6 = 244 B, D_9 = 180 B, both mod 64 == 52)
            // on BOTH SIGHASH_ALL (0x01) AND SIGHASH_ALL|ANYONECANPAY (0x81)!
            for sh in [SIGHASH_ALL, SIGHASH_ALL_ANYONECANPAY] {
                let mut lay_sh = layout.clone();
                lay_sh.sighash_type = sh;
                let lsh = TagsH256Lock::from_key(&VaultKey([0x33; 32]), lay_sh).unwrap();
                let funding = dummy_funding(lsh.public().script_pubkey(), 100_000, sh);
                let dest = TxOut {
                    value: Amount::from_sat(90_000),
                    script_pubkey: ScriptBuf::from_bytes(p2wpkh.clone()),
                };
                let tpl = SpendTemplate::for_funding(Family::Pins, &funding, vec![dest])
                    .unwrap()
                    .with_mode(SpendMode::TwoLevel)
                    .unwrap();
                let tx = tpl.tx_with(&[0x44; 32], 0);
                let pre6 = crate::tx::bip143_preimage(
                    &tx,
                    0,
                    &lsh.public().script[lsh.public().code_offsets[TIGHT_GATE]..],
                    funding.amount(),
                    u32::from(sh),
                )
                .unwrap();
                let pre9 = crate::tx::bip143_preimage(
                    &tx,
                    0,
                    &lsh.public().script[lsh.public().code_offsets[H_GATES]..],
                    funding.amount(),
                    u32::from(sh),
                )
                .unwrap();
                assert_eq!(pre6.len(), 244, "{name} sh={sh:#x} D_6 must be 244 B");
                assert_eq!(pre9.len(), 180, "{name} sh={sh:#x} D_9 must be 180 B");
                assert_eq!(pre6.len() % 64, 52);
                assert_eq!(pre9.len() % 64, 52);
            }
        }
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn live_turbo79_w2opt9_and_w1a_spends_core26_and_dead_zone_tampers() {
        let p2wpkh = [0x00u8, 0x14]
            .into_iter()
            .chain([0x42; 20])
            .collect::<Vec<_>>();
        let threads = std::thread::available_parallelism().map_or(4, std::num::NonZero::get);
        let dest = TxOut {
            value: Amount::from_sat(90_000),
            script_pubkey: ScriptBuf::from_bytes(p2wpkh),
        };

        // 1. LIVE PRODUCTION-DIFFICULTY tags-79-h256-turbo (W1a N=91, mu_cap = 1, ~8.6M tries)!
        let turbo_lock =
            TagsH256Lock::from_key(&VaultKey([0x79; 32]), TagsH256Layout::turbo_79()).unwrap();
        let turbo_funding = dummy_funding(turbo_lock.public().script_pubkey(), 100_000, 79);
        let turbo_tpl =
            SpendTemplate::for_funding(Family::Pins, &turbo_funding, vec![dest.clone()])
                .unwrap()
                .with_mode(SpendMode::TwoLevel)
                .unwrap()
                .with_width(EpochWidth::Bits20);
        let turbo_base = turbo_tpl.tx_with(&[0u8; 32], 0);
        let turbo_found = grind(
            &turbo_lock,
            &turbo_base,
            0,
            turbo_funding.amount(),
            &[0x91; 32],
            GrindSlot::Mode5LockTime,
            &crate::search::Control::new(),
            threads,
        )
        .expect("live production tags-79-h256-turbo W1a N=91 grind must succeed");
        assert_eq!(turbo_found.sol.mu, 1);
        let turbo_signed = turbo_lock
            .assemble_as(
                &turbo_found.tx,
                &turbo_funding,
                &turbo_found.sol,
                SpendMode::TwoLevel,
            )
            .unwrap();
        assert_eq!(turbo_signed.input[0].witness.len(), 53);
        let picks: Vec<(usize, i8)> = turbo_found
            .sol
            .entries
            .iter()
            .copied()
            .zip(turbo_found.sol.signs)
            .collect();
        assert!(tags_h256_discloses_picks(
            &turbo_lock.public().layout,
            &turbo_signed,
            turbo_funding.amount(),
            &picks,
        ));
        verify_tags_h256_as(
            turbo_lock.public(),
            &turbo_funding,
            &turbo_signed,
            SpendMode::TwoLevel,
        )
        .unwrap();
        verify_core26(
            &turbo_signed,
            0,
            &turbo_lock.public().script_pubkey(),
            turbo_funding.amount(),
        );

        // 2. Test-length spends for BOTH W2-Opt9 (tags-85-h256, mu_cap = 4) AND W1a (tags-87-h256, mu_cap = 1)
        //    + full negative tamper suite (including all 10 [64..=73] DER dead-zone lengths)!
        for (tag_byte, layout) in [
            (85u8, TagsH256Layout::test_85_layout()),
            (87u8, TagsH256Layout::test_layout()),
        ] {
            let lock = TagsH256Lock::from_key(&VaultKey([tag_byte; 32]), layout.clone()).unwrap();
            let fund = dummy_funding(lock.public().script_pubkey(), 100_000, tag_byte);
            let tpl = SpendTemplate::for_funding(Family::Pins, &fund, vec![dest.clone()])
                .unwrap()
                .with_mode(SpendMode::TwoLevel)
                .unwrap();
            let base = tpl.tx_with(&[0u8; 32], 0);
            let hit = grind(
                &lock,
                &base,
                0,
                fund.amount(),
                &[tag_byte ^ 0x33; 32],
                GrindSlot::Mode5LockTime,
                &crate::search::Control::new(),
                threads,
            )
            .unwrap();
            assert!((1..=layout.mu_cap).contains(&hit.sol.mu));
            let signed = lock
                .assemble_as(&hit.tx, &fund, &hit.sol, SpendMode::TwoLevel)
                .unwrap();
            assert_eq!(signed.input[0].witness.len(), 53);
            let spk = lock.public().script_pubkey();
            verify_core26(&signed, 0, &spk, fund.amount());

            let picks: Vec<(usize, i8)> =
                hit.sol.entries.iter().copied().zip(hit.sol.signs).collect();
            assert!(tags_h256_discloses_picks(
                &lock.public().layout,
                &signed,
                fund.amount(),
                &picks,
            ));

            // All 10 [64..=73] DER dead-zone lengths injected into T_0 (W[13]) MUST fail Core 26.0 + STANDARD!
            for dz_len in 64..=73usize {
                let mut bad = signed.clone();
                let mut items: Vec<Vec<u8>> =
                    bad.input[0].witness.iter().map(<[u8]>::to_vec).collect();
                items[13].resize(dz_len, 0x01);
                bad.input[0].witness = Witness::from_slice(&items);
                let raw = bitcoin::consensus::encode::serialize(&bad);
                assert!(
                    bitcoinconsensus::verify_with_flags(
                        &spk,
                        fund.amount(),
                        &raw,
                        None,
                        0,
                        bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
                    )
                    .is_err(),
                    "Core 26.0 must reject dead-zone T_0 len={dz_len} on {tag_byte}"
                );
                assert!(verify_input(&bad, 0, &spk, fund.amount(), Flags::STANDARD).is_err());
            }

            // Tampered Sigma_0 (W[12]), Tag_0 (W[36]), Idx_0 (W[50]), owner_sig (W[51]), and output -1 sat MUST fail!
            for (label, w_idx) in [
                ("Sigma_0", 12usize),
                ("Tag_0", 36),
                ("Idx_0", 50),
                ("owner_sig", 51),
            ] {
                let mut bad = signed.clone();
                let mut items: Vec<Vec<u8>> =
                    bad.input[0].witness.iter().map(<[u8]>::to_vec).collect();
                if w_idx == 50 {
                    items[w_idx] = encode_num(i64::try_from(hit.sol.w_nums[0] + 1).unwrap());
                } else {
                    items[w_idx][0] ^= 0x01;
                }
                bad.input[0].witness = Witness::from_slice(&items);
                assert!(
                    verify_tags_h256_as(lock.public(), &fund, &bad, SpendMode::TwoLevel).is_err(),
                    "gate must reject tampered {label} on {tag_byte}"
                );
                let raw = bitcoin::consensus::encode::serialize(&bad);
                assert!(
                    bitcoinconsensus::verify_with_flags(
                        &spk,
                        fund.amount(),
                        &raw,
                        None,
                        0,
                        bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
                    )
                    .is_err(),
                    "Core 26.0 must reject tampered {label} on {tag_byte}"
                );
            }
            let mut bad_out = signed.clone();
            bad_out.output[0].value = Amount::from_sat(89_999);
            assert!(
                verify_tags_h256_as(lock.public(), &fund, &bad_out, SpendMode::TwoLevel).is_err()
            );
            let raw = bitcoin::consensus::encode::serialize(&bad_out);
            assert!(bitcoinconsensus::verify_with_flags(
                &spk,
                fund.amount(),
                &raw,
                None,
                0,
                bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
            )
            .is_err());
        }
    }
}
