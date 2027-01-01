//! Zero-RIPEMD `OP_HASH256` Single-Sig Vault Locks (`tags-79-h256-turbo` and `tags-87-h256`):
//! post-quantum single-sig P2WSH eliminating `OP_HASH160` and `OP_RIPEMD160` completely from
//! Bitcoin Script (`OP_HASH256` 32-byte opening commitments + `OP_SHA256` 32-byte deferred tags),
//! raising multi-target Grover preimage resistance from `~77 b` to `~124.8 b` inside Bitcoin Core's
//! `3,600 B` P2WSH standardness limit and `201`-op consensus limit (`3,111 B / 201 ops`, `54`
//! witness items, `0` `[64..=73]` DER dead-zone hits, Dual-52 `D_6 = 244 B / D_9 = 180 B`).
//!
//! Both lock kinds share the identical `N = 84`, `H = 9`, `g = 5`, `m = 5`, `OP_15 CMSV + 3× CSV`
//! script engine and asymmetric deferred post-tag schedule `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]`,
//! differing only in `d[8]`, derivation label, and default `EpochWidth`:
//! - `tags-79-h256-turbo`: `D = [58, 59×5, 58, 59×2]`, `~10.88M` expected tries, `EpochWidth::Bits20`,
//!   `2^-78.854` unconditional all-18-key (`2^-78.994` matched-key) in-flight / `~124.8 b` Grover at rest.
//! - `tags-87-h256`: `D = [58, 59×5, 58, 59, 58]`, `~2.77B` expected tries, `EpochWidth::Bits28`,
//!   `2^-86.843` unconditional all-18-key (`2^-86.850` matched-key) in-flight / `~124.8 b` Grover at rest.

#![allow(
    clippy::indexing_slicing,
    reason = "fixed-size gate arrays (H_GATES = 9, G_TAGS = 5) and checked pool/slice bounds"
)]

use std::collections::HashSet;

use bitcoin::hashes::{sha256, sha256d, Hash};
use bitcoin::transaction::Version;
use bitcoin::{
    absolute::LockTime, Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Witness,
};
use zeroize::{ZeroizeOnDrop, Zeroizing};

use crate::derive::{self, VaultKey};
use crate::kind::LockKind;
use crate::pins::{MAX_STANDARD_P2WSH_SCRIPT, OPENING_MAX};
use crate::predicate::{self, bounds, check_windows, id_parts, lookup, signed_table, R};
use crate::script::{
    count_ops, encode_num, num, push, separators_after, tokenize, MAX_OPS, OP_1, OP_15, OP_2DROP,
    OP_2DUP, OP_3DUP, OP_ABS, OP_CHECKMULTISIGVERIFY, OP_CHECKSIGVERIFY, OP_CODESEPARATOR, OP_DROP,
    OP_EQUALVERIFY, OP_HASH160, OP_HASH256, OP_PICK, OP_RIPEMD160, OP_ROLL, OP_SHA256, OP_SIZE,
    OP_SUB,
};
use crate::spend::{Funding, SpendMode};
use crate::tags_v2::{predicate_items_sighash, SIGHASH_ALL_ANYONECANPAY};
use crate::tx::{bip143_digest, p2wsh_script_pubkey, SIGHASH_ALL};
use crate::u256::{N as SECP_N, U256};
use crate::{ec, Network, QsbError};

pub use crate::kind::TagsH256Layout;
pub use crate::tags_87::{
    arrangements_cap2, check_disclosure, entries_of, eval_schedule, G_TAGS, H_GATES, N_POOL,
    PAD_BYTES, SECOND_GATE, TIGHT_GATE, WITNESS_STACK_ITEMS,
};

/// Exact compiled witnessScript byte size for `tags-79-h256-turbo` and `tags-87-h256`.
pub const SCRIPT_BYTES: usize = 3_111;
/// Exact consensus non-push opcode count (`201 / 201`).
pub const SCRIPT_OPS: usize = 201;
/// Production window limits `[d_0 .. d_8]` for `tags-79-h256-turbo` (`2^-78.854` all-18-key / `2^-78.994` matched, `~10.88M` tries).
pub const LIMITS_79_TURBO: [u8; H_GATES] = [58, 59, 59, 59, 59, 59, 58, 59, 59];
/// Production window limits `[d_0 .. d_8]` for `tags-87-h256` (`2^-86.843` all-18-key / `2^-86.850` matched, `~2.77B` tries).
pub const LIMITS_87: [u8; H_GATES] = [58, 59, 59, 59, 59, 59, 58, 59, 58];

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

/// Verify that a compiled witnessScript contains zero `OP_RIPEMD160` (`0xa6`) or `OP_HASH160`
/// (`0xa9`) opcodes on instruction boundaries (walking push lengths via [`tokenize`] so data bytes
/// are never confused with opcodes).
pub fn assert_zero_ripemd(script: &[u8]) -> Result<(), QsbError> {
    for t in tokenize(script)? {
        if t.data.is_none() && (t.op == OP_RIPEMD160 || t.op == OP_HASH160) {
            return Err(QsbError::Setup(format!(
                "zero-RIPEMD violation: found opcode {:#04x}",
                t.op
            )));
        }
    }
    Ok(())
}

/// Deterministic cell-based scalar derivation for single-bank `N = 84` (`tags-79-h256-turbo` and
/// `tags-87-h256`): partitions `(L_59, n/2 - L_59]` into `84` equal cells of width `W > 2*L_59`,
/// Fisher-Yates shuffles the cells, and draws one jittered scalar per cell so all `2*N` signed
/// scalars remain strictly more than `2*L_59` apart. All secret temporaries (`msg`, `h`, `r_bytes`,
/// `raw_off`, `off`, `scalars`) are wiped on drop.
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

    // Pre-allocated so extending never reallocates and frees an unwiped copy of `seed`.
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

/// Build the zero-RIPEMD `tags-79-h256-turbo` / `tags-87-h256` witnessScript from 84 unique
/// 32-byte `OP_HASH256` commitments, owner compressed pubkey, and deterministic tail pad seed.
/// Audits the `[64..=73]` DER dead zone across all 9 gates, zero `OP_HASH160`/`OP_RIPEMD160`,
/// script size `<= 3,600 B`, and consensus op count `<= 201`.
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

    // Witness stack below the pool (W[0..51]): 52 items with m = 5 tag-stack margin.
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
        Lab::Tag(4),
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

    let mut s = Vec::with_capacity(SCRIPT_BYTES);
    // 1. Owner ECDSA signature check (SIGHASH_ALL)
    s.extend(push(owner_pk));
    s.push(OP_CHECKSIGVERIFY);

    // 2. Single-bank commitment pool of N = 84 32-byte OP_HASH256 commitments (pushed C_83 down to C_0)
    for c in coms.iter().rev() {
        s.extend(push(c));
    }

    // 3. Asymmetric deferred post-tag g = 5 schedule: [P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]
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

    // Group 1 — P2(0, 1): 2DUP -> open(1), open(0) -> SUB ABS (deferred ta = |w0 - w1|)
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(0))?;
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(1))?;
    s.push(OP_2DUP);
    top += 2;
    check_open(&mut s, &below, &mut pool, &mut top, 1)?;
    check_open(&mut s, &below, &mut pool, &mut top, 0)?;
    s.extend([OP_SUB, OP_ABS]);
    top -= 1;

    // Group 2 — F3sf(2, 3, 4): 3DUP -> open(4), open(3), open(2) -> SUB ABS -> immediate tag(0) -> deferred tb = w2
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(2))?;
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(3))?;
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(4))?;
    s.push(OP_3DUP);
    top += 3;
    check_open(&mut s, &below, &mut pool, &mut top, 4)?;
    check_open(&mut s, &below, &mut pool, &mut top, 3)?;
    check_open(&mut s, &below, &mut pool, &mut top, 2)?;
    s.extend([OP_SUB, OP_ABS]);
    top -= 1;
    check_tag(&mut s, &mut below, &mut pool, &mut top, 0)?;

    // Group 3 — F21(5, 6, 7): 3DUP -> open(7), open(6), open(5) -> immediate tag(1) -> SUB ABS (deferred tc = |w5 - w6|)
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(5))?;
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(6))?;
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(7))?;
    s.push(OP_3DUP);
    top += 3;
    check_open(&mut s, &below, &mut pool, &mut top, 7)?;
    check_open(&mut s, &below, &mut pool, &mut top, 6)?;
    check_open(&mut s, &below, &mut pool, &mut top, 5)?;
    check_tag(&mut s, &mut below, &mut pool, &mut top, 1)?;
    s.extend([OP_SUB, OP_ABS]);
    top -= 1;

    // Group 4 — F1(8): open(8)
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(8))?;
    check_open(&mut s, &below, &mut pool, &mut top, 8)?;

    // Deferred tags LIFO: tag(2) from tc, tag(3) from tb, tag(4) from ta
    check_tag(&mut s, &mut below, &mut pool, &mut top, 2)?;
    check_tag(&mut s, &mut below, &mut pool, &mut top, 3)?;
    check_tag(&mut s, &mut below, &mut pool, &mut top, 4)?;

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

        // Audit: no pubkey A/B may lie in the [64..=73] DER length dead zone.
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

    // 5. Star Hub D_9 checks: OP_15 CHECKMULTISIGVERIFY (15 pairs), 3x CHECKSIGVERIFY
    s.extend([
        OP_15,
        OP_CHECKMULTISIGVERIFY,
        OP_CHECKSIGVERIFY,
        OP_CHECKSIGVERIFY,
        OP_CHECKSIGVERIFY,
    ]);

    // 6. Trailing truthy push for Dual-52 SHA-256 tail alignment (D_6 = 244 B / D_9 = 180 B)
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

/// Public data of a zero-RIPEMD `OP_HASH256` single-sig vault (`tags-79-h256-turbo` or `tags-87-h256`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TagsH256Public {
    pub layout: TagsH256Layout,
    pub coms: Vec<[u8; 32]>,
    pub pubkey: [u8; 33],
    pub pad_seed: [u8; 32],
    pub script: Vec<u8>,
    /// Byte offsets right after each `OP_CODESEPARATOR` (`0` followed by 9 separator offsets = 10 digests `D_0..D_9`).
    pub code_offsets: [usize; H_GATES + 1],
}

impl TagsH256Public {
    /// Build from 84 unique 32-byte `OP_HASH256` commitments and owner pubkey. Enforces exact
    /// `3,111 B` script size, `201` consensus ops, and zero `OP_HASH160`/`OP_RIPEMD160` opcodes.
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
        // W[33..37]: 5x tag (32 B SHA-256 preimage of OP_HASH256 commitment)
        for _ in 0..G_TAGS {
            witness.push([0u8; 32]);
        }
        // W[38..42]: A_4..A_8 (5x 33 B)
        for _ in 0..5 {
            witness.push([0u8; 33]);
        }
        // W[43..51]: 9x witness numbers (max value 87 fits in 1 byte)
        for _ in 0..H_GATES {
            witness.push([1u8]);
        }
        // W[52]: owner_sig (<= 73 B)
        witness.push([0u8; 73]);
        // W[53]: witnessScript (3,111 B)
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

/// A zero-RIPEMD `OP_HASH256` single-sig vault (`tags-79-h256-turbo` or `tags-87-h256`) with its
/// secrets (zeroized on drop).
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

/// A verified `tags-79-h256-turbo` / `tags-87-h256` spend solution (9 openings, 9 signs, 5 tags, 9 witness numbers).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TagsH256Solution {
    pub entries: [usize; H_GATES],
    pub signs: [i8; H_GATES],
    pub tags: [usize; G_TAGS],
    pub w_nums: [usize; H_GATES],
}

impl TagsH256Lock {
    /// Derive vault `index` of `kind` (`Tags79H256Turbo` or `Tags87H256`) from SLIP-21 root.
    pub fn derive(
        slip21: &[u8; 32],
        network: Network,
        kind: LockKind,
        index: u32,
    ) -> Result<Self, QsbError> {
        let layout = match kind {
            LockKind::Tags79H256Turbo => TagsH256Layout::turbo_79(),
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

    /// Derive production `tags-79-h256-turbo` vault `index` from SLIP-21 root.
    pub fn derive_turbo_79(
        slip21: &[u8; 32],
        network: Network,
        index: u32,
    ) -> Result<Self, QsbError> {
        Self::derive(slip21, network, LockKind::Tags79H256Turbo, index)
    }

    /// Derive production `tags-87-h256` vault `index` from SLIP-21 root.
    pub fn derive_87(slip21: &[u8; 32], network: Network, index: u32) -> Result<Self, QsbError> {
        Self::derive(slip21, network, LockKind::Tags87H256, index)
    }

    /// Derive a `TagsH256Lock` from a per-vault `VaultKey` and `layout`.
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

    /// Public script, commitments, and layout.
    pub fn public(&self) -> &TagsH256Public {
        &self.public
    }

    /// Borrow the 84 secret scalars directly (zero copy).
    pub fn scalars(&self) -> &[U256] {
        &self.scalars
    }

    /// The P2WSH output a funding may pay, checked independently of `build_script` by rebuilding the
    /// script via [`crate::proven::tags_h256_script`] and verifying byte-for-byte equality with `self.public.script`.
    pub fn proven_script_pubkey(&self) -> Result<[u8; 34], QsbError> {
        let rebuilt = crate::proven::tags_h256_script(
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

    /// Check whether `tx` + `input_idx` + `amount` satisfies all 9 star gates, distinctness, the
    /// `g = 5` schedule, exact `mu == 1`, and non-infinity predicate items, returning the solution.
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
        let Some((tags, w_nums)) = eval_schedule(&entries) else {
            return Ok(None);
        };
        if arrangements_cap2(&entries, &tags) != 1 {
            return Ok(None);
        }
        let sh = self.public.layout.sighash_type;
        for ((z_gate, &entry), &sign) in digs.iter().zip(&entries).zip(&signs) {
            if predicate_items_sighash(z_hub, z_gate, &self.scalars[entry], sign, sh)?.is_none() {
                return Ok(None);
            }
        }
        Ok(Some(TagsH256Solution {
            entries,
            signs,
            tags,
            w_nums,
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

    /// Assemble the 54-item P2WSH witness for `tx` input `input_idx` (works for both `0x01`
    /// single-input and `0x81` multi-input consolidation). All secret buffers (`sigmas`,
    /// `tag_bytes`, `owner_u`) are zeroized on drop.
    pub fn assemble_witness(
        &self,
        tx: &Transaction,
        input_idx: usize,
        amount: u64,
        sol: &TagsH256Solution,
    ) -> Result<Witness, QsbError> {
        let (w_nums, tags) =
            check_disclosure(&sol.entries).map_err(|e| QsbError::Solution(e.to_string()))?;
        if tags != sol.tags || w_nums != sol.w_nums {
            return Err(QsbError::Solution(
                "tags-h256 solution tags/numbers do not match schedule".into(),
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
            let (t_sig, a_pk, b_pk) = predicate_items_sighash(z_hub, &z_gate, s, e, sh)?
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
        // W[33..37]: tag_4..tag_0 (32-byte SHA-256 preimages checked by OP_SHA256)
        for j in (0..G_TAGS).rev() {
            w.push(*tag_bytes[j]);
        }
        // W[38..42]: A_4..A_8
        for a in &a_keys[4..] {
            w.push(a);
        }
        // W[43..51]: witness numbers Idx(8)..Idx(0)
        for i in (0..H_GATES).rev() {
            w.push(encode_num(i64::try_from(w_nums[i]).unwrap_or(0)));
        }
        // W[52]: owner_sig
        w.push(&owner_sig);
        // W[53]: witnessScript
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
    slot_mode: crate::tags_v2::GrindSlot,
    control: &crate::search::Control,
    threads: usize,
) -> Result<TagsH256Found, QsbError> {
    let max_epochs = match slot_mode {
        crate::tags_v2::GrindSlot::Mode5LockTime => 1024u64,
        crate::tags_v2::GrindSlot::AnyoneCanPaySequence => {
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

/// Resumable multi-epoch grinder for `TagsH256Lock` (`tags-79-h256-turbo` at `EpochWidth::Bits20`
/// and `tags-87-h256` at `EpochWidth::Bits28`), returning the deterministic lowest-`k` solution
/// across threads.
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
    slot_mode: crate::tags_v2::GrindSlot,
    opts: GrindH256Options,
    control: &crate::search::Control,
    threads: usize,
) -> Result<TagsH256Found, QsbError> {
    use crate::tags_v2::Fast4;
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
        crate::tags_v2::GrindSlot::Mode5LockTime => {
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
        crate::tags_v2::GrindSlot::AnyoneCanPaySequence => {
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
        crate::tags_v2::GrindSlot::Mode5LockTime => u32::from(mode5_width.bits()),
        crate::tags_v2::GrindSlot::AnyoneCanPaySequence if has_salt => {
            u32::from(mode5_width.bits())
        }
        crate::tags_v2::GrindSlot::AnyoneCanPaySequence => 31u32,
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

    let threads = threads.max(1);
    let sh = layout.sighash_type;
    for epoch in opts.start_epoch..end_epoch {
        if control.is_cancelled() {
            return Err(QsbError::Search("cancelled".into()));
        }
        let mut tx_ep = base_tx.clone();
        let (xor_mask, or_mask, slot_from_end, epoch_limit) = match slot_mode {
            crate::tags_v2::GrindSlot::Mode5LockTime => {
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
            crate::tags_v2::GrindSlot::AnyoneCanPaySequence => {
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

                                let Some((tags, w_nums)) = eval_schedule(&entries) else {
                                    return false;
                                };
                                if arrangements_cap2(&entries, &tags) != 1 {
                                    return false;
                                }
                                for ((z_gate, &entry), &sign) in
                                    z_gates.iter().zip(&entries).zip(&signs)
                                {
                                    if predicate_items_sighash(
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
                crate::tags_v2::GrindSlot::Mode5LockTime => {
                    tx_ep.lock_time = LockTime::from_consensus(nonce_u32);
                }
                crate::tags_v2::GrindSlot::AnyoneCanPaySequence => {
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
    use crate::kind::{test_lengths, Family};
    use crate::spend::{EpochWidth, Funding, SpendTemplate};

    fn dummy_funding(spk: Vec<u8>, amount: u64, tag: u8) -> Funding {
        let fund_tx = Transaction {
            version: Version::TWO,
            lock_time: LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint::null(),
                script_sig: ScriptBuf::from_bytes(vec![tag, 1, 2, 3]),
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
        .expect("bitcoinconsensus must accept");
    }

    #[test]
    fn prod_scripts_size_ops_zero_ripemd_alignment_and_proven() {
        for (name, layout, expected_body) in [
            (
                "tags-79-h256-turbo",
                TagsH256Layout::turbo_79(),
                &crate::proven::TAGS79_H256_TURBO_BODY,
            ),
            (
                "tags-87-h256",
                TagsH256Layout::prod_87(),
                &crate::proven::TAGS87_H256_BODY,
            ),
            (
                "tags-h256-test",
                test_lengths::tags_h256(),
                &crate::proven::TAGS87_H256_TEST_BODY,
            ),
        ] {
            let lock = TagsH256Lock::from_key(&VaultKey([0x11; 32]), layout).unwrap();
            let p = lock.public();
            assert_eq!(p.script.len(), SCRIPT_BYTES, "{name} must be 3,111 B");
            assert_eq!(count_ops(&p.script).unwrap(), SCRIPT_OPS, "{name} 201 ops");
            assert_eq!(p.coms.len(), N_POOL);

            // Explicit zero-RIPEMD verification: zero OP_HASH160 (0xa9) or OP_RIPEMD160 (0xa6).
            assert_zero_ripemd(&p.script).unwrap();
            for tok in tokenize(&p.script).unwrap() {
                if tok.data.is_none() {
                    assert_ne!(tok.op, OP_HASH160, "{name} must not emit OP_HASH160");
                    assert_ne!(tok.op, OP_RIPEMD160, "{name} must not emit OP_RIPEMD160");
                }
            }

            // Proven script rebuild matches byte-for-byte, and fixed body matches Lean constant.
            let body_start = 35 + N_POOL * 33;
            assert_eq!(
                &p.script[body_start..body_start + 286],
                &expected_body[..],
                "{name} body mismatch"
            );
            assert_eq!(
                lock.proven_script_pubkey().unwrap().as_slice(),
                p.script_pubkey().as_slice(),
                "{name} proven spk mismatch"
            );

            // Dual-52 alignment: D_6 = 244 B and D_9 = 180 B (both mod 64 == 52).
            let funding = dummy_funding(p.script_pubkey(), 100_000, 1);
            let dest = TxOut {
                value: Amount::from_sat(90_000),
                script_pubkey: ScriptBuf::from_bytes(
                    [0x00, 0x14].into_iter().chain([0x22; 20]).collect(),
                ),
            };
            let tpl = SpendTemplate::for_funding(Family::Pins, &funding, vec![dest])
                .unwrap()
                .with_mode(SpendMode::TwoLevel)
                .unwrap();
            let tx = tpl.tx_with(&[0x33; 32], 0);
            let pre6 = crate::tx::bip143_preimage(
                &tx,
                0,
                &p.script[p.code_offsets[TIGHT_GATE]..],
                funding.amount(),
                u32::from(SIGHASH_ALL),
            )
            .unwrap();
            let pre8 = crate::tx::bip143_preimage(
                &tx,
                0,
                &p.script[p.code_offsets[8]..],
                funding.amount(),
                u32::from(SIGHASH_ALL),
            )
            .unwrap();
            let pre9 = crate::tx::bip143_preimage(
                &tx,
                0,
                &p.script[p.code_offsets[H_GATES]..],
                funding.amount(),
                u32::from(SIGHASH_ALL),
            )
            .unwrap();
            assert_eq!(pre6.len(), 244, "{name} D_6");
            assert_eq!(pre8.len(), 206, "{name} D_8");
            assert_eq!(pre9.len(), 180, "{name} D_9");
            assert_eq!(pre6.len() % 64, 52, "{name} D_6 mod 64");
            assert_eq!(pre9.len() % 64, 52, "{name} D_9 mod 64");

            // Check worst-case spend vsize (1,394 vB for 1 P2WPKH + 34 B OP_RETURN).
            let p2wpkh: Vec<u8> = [0x00, 0x14].into_iter().chain([0x44; 20]).collect();
            let vsize = p.spend_vsize(&[&p2wpkh]);
            assert!(
                (1_388..=1_402).contains(&vsize),
                "{name}: expected ~1,394 vB, got {vsize}"
            );
        }

        // assert_zero_ripemd rejects bare OP_HASH160 / OP_RIPEMD160 but allows them inside data pushes.
        assert!(assert_zero_ripemd(&[OP_HASH160]).is_err());
        assert!(assert_zero_ripemd(&[OP_RIPEMD160]).is_err());
        assert!(assert_zero_ripemd(&[0x02, OP_HASH160, OP_RIPEMD160, OP_1]).is_ok());

        // Verify tight_gate / second_gate / epoch_width for both production layouts.
        let turbo = TagsH256Layout::turbo_79();
        assert_eq!(turbo.tight_gate(), TIGHT_GATE);
        assert_eq!(turbo.second_gate(), Some(SECOND_GATE));
        assert_eq!(turbo.epoch_width(), EpochWidth::Bits20);

        let prod87 = TagsH256Layout::prod_87();
        assert_eq!(prod87.tight_gate(), TIGHT_GATE);
        assert_eq!(prod87.second_gate(), Some(8));
        assert_eq!(prod87.epoch_width(), EpochWidth::Bits28);
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn tags_h256_gate8_d58_spend_core26_and_bit_flip_rejections() {
        use crate::spend::SearchSeed;
        use crate::tags_v2::GrindSlot;

        // Exercise the exact balanced `d[8] = 58` (`sigma_first = true`, `D_8 = 206 B`) Gate-8
        // bytecode path of production `tags-87-h256` end-to-end against Rust interpreter and
        // Bitcoin Core 26.0 (`bitcoinconsensus`).
        let bal_gate8_layout = TagsH256Layout {
            d: [58, 59, 59, 59, 59, 59, 59, 59, 58],
            ..test_lengths::tags_h256()
        };
        let lock = TagsH256Lock::from_key(&VaultKey([0x88; 32]), bal_gate8_layout).unwrap();
        let p = lock.public();
        assert_eq!(p.script.len(), SCRIPT_BYTES);
        assert_eq!(count_ops(&p.script).unwrap(), SCRIPT_OPS);
        assert_zero_ripemd(&p.script).unwrap();
        // Tail from Gate 8 (`code_offsets[8]`) through end of body must match `TAGS87_H256_BODY[255..]`.
        let body_start = 35 + N_POOL * 33;
        assert_eq!(p.code_offsets[8], body_start + 255);
        assert_eq!(
            &p.script[body_start + 255..body_start + 286],
            &crate::proven::TAGS87_H256_BODY[255..]
        );

        let spk = p.script_pubkey();
        let funding = dummy_funding(spk.clone(), 500_000, 12);
        let dest = TxOut {
            value: Amount::from_sat(490_000),
            script_pubkey: ScriptBuf::from_bytes(
                [0x00, 0x14].into_iter().chain([0x66; 20]).collect(),
            ),
        };
        let tpl = SpendTemplate::for_funding(Family::Pins, &funding, vec![dest])
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap();
        let base_tx = tpl.tx_with(&[0u8; 32], 0);
        let seed = SearchSeed::saved([0x87; 32]);
        let ctrl = crate::search::Control::new();

        let found = grind(
            &lock,
            &base_tx,
            0,
            funding.amount(),
            seed.expose(),
            GrindSlot::Mode5LockTime,
            &ctrl,
            std::thread::available_parallelism().map_or(4, std::num::NonZeroUsize::get),
        )
        .unwrap();
        assert_eq!(
            lock.verify_tx(&found.tx, 0, funding.amount()).unwrap(),
            Some(found.sol.clone())
        );

        let signed = lock
            .assemble_as(&found.tx, &funding, &found.sol, SpendMode::TwoLevel)
            .unwrap();
        verify_core26(&signed, 0, &spk, funding.amount());

        // Single-bit flips on Gate 8's witness items (Sigma_8=W[0], B_8=W[1], T_8=W[21], A_8=W[42])
        // must be rejected by both gate and interpreter.
        let orig_wit: Vec<Vec<u8>> = signed.input[0].witness.iter().map(<[u8]>::to_vec).collect();
        for slot in [0usize, 1, 21, 42] {
            let mut bad = signed.clone();
            let mut w = orig_wit.clone();
            w[slot][0] ^= 0x01;
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(
                verify_tags_h256_as(lock.public(), &funding, &bad, SpendMode::TwoLevel).is_err(),
                "Gate 8 bit flip in slot {slot} must be rejected by gate"
            );
            assert!(
                verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err(),
                "Gate 8 bit flip in slot {slot} must be rejected by interp"
            );
        }
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn tags_h256_spend_cross_lock_and_bit_flip_rejections() {
        use crate::spend::SearchSeed;
        use crate::tags_v2::GrindSlot;

        let lock =
            TagsH256Lock::from_key(&VaultKey([0x77; 32]), test_lengths::tags_h256()).unwrap();
        let other_lock =
            TagsH256Lock::from_key(&VaultKey([0x78; 32]), test_lengths::tags_h256()).unwrap();
        let spk = lock.public().script_pubkey();
        let funding = dummy_funding(spk.clone(), 500_000, 9);
        let dest = TxOut {
            value: Amount::from_sat(490_000),
            script_pubkey: ScriptBuf::from_bytes(
                [0x00, 0x14].into_iter().chain([0x55; 20]).collect(),
            ),
        };
        let tpl = SpendTemplate::for_funding(Family::Pins, &funding, vec![dest])
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap();
        let base_tx = tpl.tx_with(&[0u8; 32], 0);
        let seed = SearchSeed::saved([0x42; 32]);
        let ctrl = crate::search::Control::new();

        let found = grind(
            &lock,
            &base_tx,
            0,
            funding.amount(),
            seed.expose(),
            GrindSlot::Mode5LockTime,
            &ctrl,
            4,
        )
        .unwrap();
        assert_eq!(
            lock.verify_tx(&found.tx, 0, funding.amount()).unwrap(),
            Some(found.sol.clone())
        );

        let signed = lock
            .assemble_as(&found.tx, &funding, &found.sol, SpendMode::TwoLevel)
            .unwrap();
        verify_core26(&signed, 0, &spk, funding.amount());

        // Cross-lock witness rejection: another lock must reject this signed tx.
        let other_funding = dummy_funding(other_lock.public().script_pubkey(), 500_000, 9);
        assert!(verify_tags_h256_as(
            other_lock.public(),
            &other_funding,
            &signed,
            SpendMode::TwoLevel
        )
        .is_err());

        // Disclosure picks check matches.
        let picks: Vec<(usize, i8)> = found
            .sol
            .entries
            .iter()
            .copied()
            .zip(found.sol.signs)
            .collect();
        assert!(tags_h256_discloses_picks(
            &lock.public().layout,
            &signed,
            funding.amount(),
            &picks,
        ));
        let mut wrong_picks = picks;
        wrong_picks[0].1 = -wrong_picks[0].1;
        assert!(!tags_h256_discloses_picks(
            &lock.public().layout,
            &signed,
            funding.amount(),
            &wrong_picks,
        ));

        // Single-bit mutations across openings (Sigma), tags, T, A, B, dummy, m, owner_sig:
        let orig_wit: Vec<Vec<u8>> = signed.input[0].witness.iter().map(<[u8]>::to_vec).collect();
        assert_eq!(orig_wit.len(), WITNESS_STACK_ITEMS + 1);
        for slot in [0usize, 1, 7, 13, 19, 23, 29, 33, 37, 43, 52] {
            let mut bad = signed.clone();
            let mut w = orig_wit.clone();
            w[slot][0] ^= 0x01;
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(
                verify_tags_h256_as(lock.public(), &funding, &bad, SpendMode::TwoLevel).is_err(),
                "single-bit flip in witness slot {slot} must be rejected"
            );
            assert!(
                verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err(),
                "interp must reject bit flip in slot {slot}"
            );
        }
        // Non-empty dummy (W[6]) violates NULLDUMMY.
        {
            let mut bad = signed.clone();
            let mut w = orig_wit;
            w[6] = vec![0x01];
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err());
        }
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn tags_h256_0x81_multi_input_consolidation() {
        use crate::tags_v2::GrindSlot;

        let mut layout = test_lengths::tags_h256();
        layout.sighash_type = SIGHASH_ALL_ANYONECANPAY;
        let lock0 = TagsH256Lock::from_key(&VaultKey([0x81; 32]), layout.clone()).unwrap();
        let lock1 = TagsH256Lock::from_key(&VaultKey([0x82; 32]), layout).unwrap();
        let f0 = dummy_funding(lock0.public().script_pubkey(), 200_000, 10);
        let f1 = dummy_funding(lock1.public().script_pubkey(), 300_000, 11);

        let mut tx = Transaction {
            version: Version::TWO,
            lock_time: LockTime::ZERO,
            input: vec![
                TxIn {
                    previous_output: f0.outpoint(),
                    script_sig: ScriptBuf::new(),
                    sequence: Sequence(0x8000_0000),
                    witness: Witness::new(),
                },
                TxIn {
                    previous_output: f1.outpoint(),
                    script_sig: ScriptBuf::new(),
                    sequence: Sequence(0x8000_0000),
                    witness: Witness::new(),
                },
            ],
            output: vec![TxOut {
                value: Amount::from_sat(495_000),
                script_pubkey: ScriptBuf::from_bytes(
                    [0x00, 0x14].into_iter().chain([0x99; 20]).collect(),
                ),
            }],
        };

        let ctrl = crate::search::Control::new();
        let found0 = grind(
            &lock0,
            &tx,
            0,
            f0.amount(),
            &[0xa1; 32],
            GrindSlot::AnyoneCanPaySequence,
            &ctrl,
            4,
        )
        .unwrap();
        tx.input[0].sequence = found0.tx.input[0].sequence;

        let found1 = grind(
            &lock1,
            &tx,
            1,
            f1.amount(),
            &[0xa2; 32],
            GrindSlot::AnyoneCanPaySequence,
            &ctrl,
            4,
        )
        .unwrap();
        tx.input[1].sequence = found1.tx.input[1].sequence;

        tx.input[0].witness = lock0
            .assemble_witness(&tx, 0, f0.amount(), &found0.sol)
            .unwrap();
        tx.input[1].witness = lock1
            .assemble_witness(&tx, 1, f1.amount(), &found1.sol)
            .unwrap();

        verify_core26(&tx, 0, &lock0.public().script_pubkey(), f0.amount());
        verify_core26(&tx, 1, &lock1.public().script_pubkey(), f1.amount());
    }
}
