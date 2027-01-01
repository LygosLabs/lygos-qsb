//! Standard Lock v2 (`tags-80-v2`, `opt-v2-57-58-d5d6`): post-quantum single-sig P2WSH with
//! Lean-certified `2^-79.725` unconditional all-16-key (`2^-79.999` matched-key) forgery bound
//! (`3,592 B <= 3,600 B`, `201 / 201` consensus ops, `49` witness items).
//!
//! Combines:
//! - Dual-bank `OP_IF <K=41> OP_ELSE <K=41> OP_ENDIF <73>` (`N = 114` active per bank, `155` `PUSH(20)`s)
//!   with strict cross-bank `mu_total = 1` replay prevention (rejects all-shared draws),
//! - Deferred post-tag `g = 4` schedule `[2, 2+1, 2, f]` (`68.45%` `mu = 1` acceptance),
//! - Star-topology `(D_i, D_8)` gates with `OP_SIZE OP_PICK` + `OP_12 OP_CHECKMULTISIGVERIFY`,
//! - Window profile `[59, 59, 59, 59, 59, 57, 58, 59]` + `PUSH(16)` (`17 B`) tail so both `D_5` (`244 B`)
//!   and `D_8` (`180 B`) align to `pre_len % 64 = 52` (`q = 11`, `r = 0`, 4-compression floor on both `0x01`
//!   and `0x81`).

#![allow(
    clippy::indexing_slicing,
    reason = "fixed-size gate arrays (H_GATES = 8, G_TAGS = 4) and checked pool/slice bounds"
)]

use bitcoin::hashes::{ripemd160, sha256, Hash};
use bitcoin::transaction::Version;
use bitcoin::{
    absolute::LockTime, Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Witness,
};
use zeroize::Zeroizing;

use crate::derive::{self, VaultKey};
use crate::kind::{LockKind, TagsV2Layout};
use crate::pins::{
    MAX_STANDARD_P2WSH_ITEM, MAX_STANDARD_P2WSH_ITEMS, MAX_STANDARD_P2WSH_SCRIPT, OPENING_MAX,
};
use crate::predicate::{self, bounds, check_windows, id_parts, lookup, signed_table, R};
use crate::script::{
    count_ops, encode_num, num, push, separators_after, MAX_OPS, OP_1, OP_12, OP_2DROP, OP_2DUP,
    OP_3DUP, OP_ABS, OP_CHECKMULTISIGVERIFY, OP_CHECKSIGVERIFY, OP_CODESEPARATOR, OP_ELSE,
    OP_ENDIF, OP_EQUALVERIFY, OP_HASH160, OP_IF, OP_PICK, OP_RIPEMD160, OP_ROLL, OP_SIZE, OP_SUB,
};
use crate::spend::{Funding, SpendMode};
use crate::tx::{bip143_digest, p2wsh_script_pubkey, SIGHASH_ALL};
use crate::u256::{N as SECP_N, U256};
use crate::{ec, Network, QsbError};

/// `SIGHASH_ALL | SIGHASH_ANYONECANPAY` for `O(k)` multi-input consolidation without `OP_RETURN`.
pub const SIGHASH_ALL_ANYONECANPAY: u8 = 0x81;

/// Active pool size per bank (`N = 114`).
pub const N_POOL: usize = 114;
/// Private commitments per bank (`K = 41`).
pub const K_PRIVATE: usize = 41;
/// Shared commitments present in both banks (`N - K = 73`).
pub const N_SHARED: usize = N_POOL - K_PRIVATE;
/// Star-topology gates (`D_0 .. D_7` paired against hub `D_8`).
pub const H_GATES: usize = 8;
/// Deferred post-tag count (`g = 4`).
pub const G_TAGS: usize = 4;
/// Trailing truthy push size (`PUSH(16)` = `1 + 16 = 17 B`) aligning both `D_5` and `D_8` to `mod 64 = 52`.
pub const PAD_BYTES: usize = 17;
/// Window limits `[d_0 .. d_7]` for `opt-v2-57-58-d5d6`.
pub const LIMITS: [u8; H_GATES] = [59, 59, 59, 59, 59, 57, 58, 59];
/// Tightest gate (`d = 57` at `D_5`).
pub const TIGHT_GATE: usize = 5;
/// Secondary tight gate (`d = 58` at `D_6`).
pub const SECOND_GATE: usize = 6;
/// Witness items excluding `witnessScript` (`W[0..47]`).
pub const WITNESS_STACK_ITEMS: usize = 48;

fn hash160(data: &[u8]) -> [u8; 20] {
    let s = sha256::Hash::hash(data);
    ripemd160::Hash::hash(s.as_byte_array()).to_byte_array()
}

fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    sha256::Hash::hash(data).to_byte_array()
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

/// Deterministic cell-based scalar derivation for dual-bank `N = 114`: partitions `(L_59, n/2 - L_59]` into
/// `N` equal cells of width `W > 2*L_59`, shuffles the cells, assigns `N - K` cells to `shared`, and draws
/// independent jittered scalars in the remaining `K` cells for `bank0_priv` (lower half of spread) and
/// `bank1_priv` (upper half of spread, separated by `> 2*L_57` so combined-bank filtering has zero collisions).
type DualBankScalars = (
    Zeroizing<Vec<U256>>,
    Zeroizing<Vec<U256>>,
    Zeroizing<Vec<U256>>,
);

fn derive_dual_bank_scalars(
    seed: &[u8; 32],
    n_shared: usize,
    k_priv: usize,
) -> Result<DualBankScalars, QsbError> {
    let n = n_shared + k_priv;
    if n != N_POOL {
        return Err(QsbError::Setup(format!(
            "tags-v2 dual-bank count {n} != {N_POOL}"
        )));
    }
    let (_, l_max) = bounds(59)?;
    let (_, l_57) = bounds(57)?;
    let half = SECP_N.shr(1);
    let two_l = l_max.shl(1);
    let lo = l_max.overflowing_add(&U256::ONE).0;
    let hi = half.overflowing_sub(&l_max).0;
    let span = hi.overflowing_sub(&lo).0;
    let width = div_small(&span, n as u64);
    let spread = width
        .overflowing_sub(&two_l)
        .0
        .overflowing_sub(&U256::ONE)
        .0;
    let gap = l_57.shl(1).overflowing_add(&U256::ONE).0;
    let half_spread = spread.overflowing_sub(&gap).0.shr(1);
    let upper_base = half_spread.overflowing_add(&gap).0;

    let mut cells: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        let mut msg = Zeroizing::new([0u8; 40]);
        msg[..32].copy_from_slice(seed);
        msg[32..].copy_from_slice(&(i as u64).to_le_bytes());
        let h = Zeroizing::new(sha256_bytes(&*msg));
        let mut r_bytes = Zeroizing::new([0u8; 8]);
        r_bytes.copy_from_slice(&h[..8]);
        let r = usize::try_from(u64::from_le_bytes(*r_bytes) % (i as u64 + 1)).unwrap_or(0);
        cells.swap(i, r);
    }

    let draw_in_range =
        |tag: &[u8], idx: usize, cell: usize, base_off: U256, range: U256| -> U256 {
            let mut msg = Zeroizing::new(Vec::with_capacity(32 + tag.len() + 8));
            msg.extend_from_slice(seed);
            msg.extend_from_slice(tag);
            msg.extend_from_slice(&(idx as u64).to_le_bytes());
            let h = Zeroizing::new(sha256_bytes(&msg));
            let raw_off = Zeroizing::new(U256::from_be_bytes(&h));
            let sb = range.bits();
            let shift = 256u32.saturating_sub(sb.saturating_sub(1));
            let off = Zeroizing::new(raw_off.shr(shift));
            lo.overflowing_add(&mul_small(&width, cell as u64))
                .0
                .overflowing_add(&base_off)
                .0
                .overflowing_add(&off)
                .0
        };

    let mut shared = Zeroizing::new(Vec::with_capacity(n_shared));
    for (i, &cell) in cells.iter().enumerate().take(n_shared) {
        shared.push(draw_in_range(
            b"tags-v2/shared",
            i,
            cell,
            U256::ZERO,
            spread,
        ));
    }
    let mut bank0_priv = Zeroizing::new(Vec::with_capacity(k_priv));
    for (i, &cell) in cells.iter().skip(n_shared).take(k_priv).enumerate() {
        bank0_priv.push(draw_in_range(
            b"tags-v2/bank0",
            i,
            cell,
            U256::ZERO,
            half_spread,
        ));
    }
    let mut bank1_priv = Zeroizing::new(Vec::with_capacity(k_priv));
    for (i, &cell) in cells.iter().skip(n_shared).take(k_priv).enumerate() {
        bank1_priv.push(draw_in_range(
            b"tags-v2/bank1",
            i,
            cell,
            upper_base,
            half_spread,
        ));
    }

    Ok((shared, bank0_priv, bank1_priv))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Lab {
    Sigma(usize),
    A(usize),
    B(usize),
    T(usize),
    Dummy,
    M12,
    Tag(usize),
    Idx(usize),
}

/// Build the Standard Lock v2 (`opt-v2-57-58-d5d6`) witnessScript from public commitments, owner pubkey,
/// and deterministic tail pad seed. Audits the `[64..=73]` DER dead zone at every gate, script size `<= 3,600 B`,
/// and consensus op count `<= 201`.
#[allow(
    clippy::too_many_lines,
    reason = "sequential Bitcoin Script emission with symbolic stack tracking"
)]
pub fn build_script(
    layout: &TagsV2Layout,
    owner_pk: &[u8; 33],
    shared_coms: &[[u8; 20]],
    bank0_coms: &[[u8; 20]],
    bank1_coms: &[[u8; 20]],
    pad_seed: &[u8; 32],
) -> Result<Vec<u8>, QsbError> {
    if shared_coms.len() + bank0_coms.len() != N_POOL
        || bank0_coms.len() != layout.k_private
        || bank1_coms.len() != layout.k_private
    {
        return Err(QsbError::Setup(
            "tags-v2 commitment pool size mismatch".into(),
        ));
    }

    // Witness stack below the pool (W[0..45]): 46 items.
    let mut below: Vec<Lab> = vec![
        Lab::Sigma(7),
        Lab::B(7),
        Lab::Sigma(6),
        Lab::B(6),
        Lab::Sigma(5),
        Lab::B(5),
        Lab::Dummy,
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
        Lab::M12,
        Lab::B(4),
        Lab::B(3),
        Lab::B(2),
        Lab::B(1),
        Lab::B(0),
        Lab::A(0),
        Lab::A(1),
        Lab::A(2),
        Lab::A(3),
        Lab::A(4),
        Lab::Tag(3),
        Lab::Tag(2),
        Lab::Tag(1),
        Lab::Tag(0),
        Lab::A(5),
        Lab::A(6),
        Lab::T(7),
        Lab::A(7),
        Lab::Idx(7),
        Lab::Idx(6),
        Lab::Idx(5),
        Lab::Idx(4),
        Lab::Idx(3),
        Lab::Idx(2),
        Lab::Idx(1),
        Lab::Idx(0),
    ];

    let mut s = Vec::with_capacity(MAX_STANDARD_P2WSH_SCRIPT);
    // 1. Owner ECDSA signature check (SIGHASH_ALL)
    s.extend(push(owner_pk));
    s.push(OP_CHECKSIGVERIFY);

    // 2. Dual-bank commitment pool: IF <K priv_0> ELSE <K priv_1> ENDIF <N-K shared>
    s.push(OP_IF);
    for c in bank0_coms.iter().rev() {
        s.extend(push(c));
    }
    s.push(OP_ELSE);
    for c in bank1_coms.iter().rev() {
        s.extend(push(c));
    }
    s.push(OP_ENDIF);
    for c in shared_coms.iter().rev() {
        s.extend(push(c));
    }

    // 3. Deferred post-tag g = 4 schedule Opt2212f: [Pair2(0,1), Fused2+1(2,3,4 -> tag_0), Pair2(5,6), Free(7), tags 1..3]
    let mut pool = N_POOL;
    let mut top = 0usize;

    let depth_of = |below: &[Lab], pool: usize, top: usize, lab: Lab| -> Result<i64, QsbError> {
        let pos = below
            .iter()
            .position(|x| *x == lab)
            .ok_or_else(|| QsbError::Setup(format!("tags-v2 missing stack label {lab:?}")))?;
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
        s.extend([OP_PICK, OP_HASH160, OP_EQUALVERIFY]);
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
        s.extend([OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY]);
        below.retain(|x| *x != Lab::Tag(tag_id));
        *top -= 1;
        Ok(())
    };

    // Pair 0: Idx(0), Idx(1) -> 2DUP -> open(1), open(0) -> SUB ABS
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(0))?;
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(1))?;
    s.push(OP_2DUP);
    top += 2;
    check_open(&mut s, &below, &mut pool, &mut top, 1)?;
    check_open(&mut s, &below, &mut pool, &mut top, 0)?;
    s.extend([OP_SUB, OP_ABS]);
    top -= 1;

    // Fused 2+1: Idx(2), Idx(3), Idx(4) -> 3DUP -> open(4), open(3), open(2) -> tag(0) -> SUB ABS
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

    // Pair 2: Idx(5), Idx(6) -> 2DUP -> open(6), open(5) -> SUB ABS
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(5))?;
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(6))?;
    s.push(OP_2DUP);
    top += 2;
    check_open(&mut s, &below, &mut pool, &mut top, 6)?;
    check_open(&mut s, &below, &mut pool, &mut top, 5)?;
    s.extend([OP_SUB, OP_ABS]);
    top -= 1;

    // Free: Idx(7) -> open(7)
    roll_label(&mut s, &mut below, pool, &mut top, Lab::Idx(7))?;
    check_open(&mut s, &below, &mut pool, &mut top, 7)?;

    // Deferred tags: tag(1), tag(2), tag(3)
    check_tag(&mut s, &mut below, &mut pool, &mut top, 1)?;
    check_tag(&mut s, &mut below, &mut pool, &mut top, 2)?;
    check_tag(&mut s, &mut below, &mut pool, &mut top, 3)?;

    if top != 0 || pool != N_POOL - H_GATES - G_TAGS {
        return Err(QsbError::Setup("tags-v2 schedule stack imbalance".into()));
    }

    // 4. Star-topology gates 0..7 with interleaved OP_2DROPs and OP_SIZE OP_PICK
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
        if target_pool > pool || target_pool % 2 != 0 {
            return Err(QsbError::Setup(format!(
                "gate {i}: unreachable target_pool={target_pool} from pool={pool}"
            )));
        }
        let drops = (pool - target_pool) / 2;
        s.extend(std::iter::repeat_n(OP_2DROP, drops));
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
        return Err(QsbError::Setup("odd remaining pool before hub".into()));
    }
    s.extend(std::iter::repeat_n(OP_2DROP, pool / 2));
    s.push(OP_CODESEPARATOR);

    // 5. Star Hub D_8 checks: (T_7, A_7), OP_12 CHECKMULTISIGVERIFY (12 pairs), 3x CHECKSIGVERIFY
    s.extend([
        OP_CHECKSIGVERIFY,
        OP_12,
        OP_CHECKMULTISIGVERIFY,
        OP_CHECKSIGVERIFY,
        OP_CHECKSIGVERIFY,
        OP_CHECKSIGVERIFY,
    ]);

    // 6. Trailing truthy push for SHA-256 tail alignment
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

    if s.len() > MAX_STANDARD_P2WSH_SCRIPT {
        return Err(QsbError::Setup(format!(
            "script {} B > {MAX_STANDARD_P2WSH_SCRIPT} B",
            s.len()
        )));
    }
    let ops = count_ops(&s)?;
    if ops > MAX_OPS {
        return Err(QsbError::Setup(format!("script {ops} ops > {MAX_OPS}")));
    }
    Ok(s)
}

/// Public data of a Standard Lock v2 vault.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TagsV2Public {
    pub layout: TagsV2Layout,
    pub shared_coms: Vec<[u8; 20]>,
    pub bank0_coms: Vec<[u8; 20]>,
    pub bank1_coms: Vec<[u8; 20]>,
    pub pubkey: [u8; 33],
    pub pad_seed: [u8; 32],
    pub script: Vec<u8>,
    /// Byte offsets right after each `OP_CODESEPARATOR` (`0` followed by 8 separator offsets = 9 digests `D_0..D_8`).
    pub code_offsets: [usize; H_GATES + 1],
}

impl TagsV2Public {
    /// Build from public commitments and owner pubkey (used for keyless vsize bounds and verification).
    pub fn for_layout(
        layout: TagsV2Layout,
        shared_coms: Vec<[u8; 20]>,
        bank0_coms: Vec<[u8; 20]>,
        bank1_coms: Vec<[u8; 20]>,
        pubkey: [u8; 33],
        pad_seed: &[u8; 32],
    ) -> Result<Self, QsbError> {
        if !matches!(layout.sighash_type, SIGHASH_ALL | SIGHASH_ALL_ANYONECANPAY) {
            return Err(QsbError::Setup(format!(
                "tags-80-v2 unsupported sighash_type=0x{:02x} (expected 0x01 or 0x81)",
                layout.sighash_type
            )));
        }
        if layout.k_private > N_POOL {
            return Err(QsbError::Setup(format!(
                "tags-v2 k_private={} exceeds N_POOL={N_POOL}",
                layout.k_private
            )));
        }
        let mut seen_coms = std::collections::HashSet::with_capacity(
            shared_coms.len() + bank0_coms.len() + bank1_coms.len(),
        );
        for c in shared_coms
            .iter()
            .chain(bank0_coms.iter())
            .chain(bank1_coms.iter())
        {
            if !seen_coms.insert(*c) {
                return Err(QsbError::Setup(
                    "tags-80-v2 duplicate commitment in pool".into(),
                ));
            }
        }
        let script = build_script(
            &layout,
            &pubkey,
            &shared_coms,
            &bank0_coms,
            &bank1_coms,
            pad_seed,
        )?;
        let seps = separators_after(&script)?;
        if seps.len() != H_GATES {
            return Err(QsbError::Setup(format!(
                "tags-v2 expected {H_GATES} separators, got {}",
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
            shared_coms,
            bank0_coms,
            bank1_coms,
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
        // W[0..5]: 3x (Sigma <= OPENING_MAX, B = 33 B)
        for _ in 0..3 {
            witness.push([0u8; OPENING_MAX]);
            witness.push([0u8; 33]);
        }
        // W[6]: dummy ""
        witness.push([]);
        // W[7..11]: 5x Sigma <= OPENING_MAX
        for _ in 0..5 {
            witness.push([0u8; OPENING_MAX]);
        }
        // W[12..18]: T_0..T_6
        for &d in &self.layout.d[..7] {
            witness.push(vec![0u8; usize::from(d)]);
        }
        // W[19]: m = 12 (1 byte)
        witness.push([12u8]);
        // W[20..24]: B_4..B_0 (5x 33 B)
        for _ in 0..5 {
            witness.push([0u8; 33]);
        }
        // W[25..29]: A_0..A_4 (5x 33 B)
        for _ in 0..5 {
            witness.push([0u8; 33]);
        }
        // W[30..33]: 4x tag (32 B)
        for _ in 0..G_TAGS {
            witness.push([0u8; 32]);
        }
        // W[34..37]: A_5, A_6, T_7, A_7
        witness.push([0u8; 33]);
        witness.push([0u8; 33]);
        witness.push(vec![0u8; usize::from(self.layout.d[7])]);
        witness.push([0u8; 33]);
        // W[38..45]: 8x witness numbers (max value 119 fits in 1 byte)
        for _ in 0..H_GATES {
            witness.push([1u8]);
        }
        // W[46]: branch selector (IF = 1 byte [0x01], ELSE = 0 bytes)
        witness.push([0x01]);
        // W[47]: owner_sig (<= 73 B)
        witness.push([0u8; 73]);
        // W[48]: witnessScript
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

/// A Standard Lock v2 vault with its secrets (zeroized on drop).
pub struct TagsV2Lock {
    public: TagsV2Public,
    owner_sk: Zeroizing<[u8; 32]>,
    shared: Zeroizing<Vec<U256>>,
    bank0_priv: Zeroizing<Vec<U256>>,
    bank1_priv: Zeroizing<Vec<U256>>,
}

impl std::fmt::Debug for TagsV2Lock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TagsV2Lock")
            .field("public", &self.public)
            .finish_non_exhaustive()
    }
}

/// A verified Standard Lock v2 spend solution (bank selection, 8 openings, 8 signs, 4 tags, 8 witness numbers).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TagsV2Solution {
    pub branch_if: bool,
    pub entries: [usize; H_GATES],
    pub signs: [i8; H_GATES],
    pub tags: [usize; G_TAGS],
    pub w_nums: [usize; H_GATES],
}

impl TagsV2Lock {
    /// Derive production `tags-80-v2` (`opt-v2-57-58-d5d6`) vault `index` from SLIP-21 key.
    pub fn derive(slip21: &[u8; 32], network: Network, index: u32) -> Result<Self, QsbError> {
        let key = derive::vault_key(slip21, network, LockKind::Tags80V2, index)?;
        Self::from_key(&key, TagsV2Layout::opt_v2())
    }

    /// Derive a `TagsV2Lock` with a custom layout (e.g. `0x81` consolidation or `test_lengths::tags_v2()`).
    pub fn from_key(key: &VaultKey, layout: TagsV2Layout) -> Result<Self, QsbError> {
        if !matches!(layout.sighash_type, SIGHASH_ALL | SIGHASH_ALL_ANYONECANPAY) {
            return Err(QsbError::Setup(format!(
                "tags-80-v2 unsupported sighash_type=0x{:02x} (expected 0x01 or 0x81)",
                layout.sighash_type
            )));
        }
        if layout.k_private > N_POOL {
            return Err(QsbError::Setup(format!(
                "tags-v2 k_private={} exceeds N_POOL={N_POOL}",
                layout.k_private
            )));
        }
        let mut sk_msg = Zeroizing::new([0u8; 40]);
        sk_msg[..32].copy_from_slice(&key.0);
        sk_msg[32..].copy_from_slice(b"owner_sk");
        let owner_secret = Zeroizing::new(sha256_bytes(&*sk_msg));
        let owner_u = Zeroizing::new(U256::from_be_bytes(&owner_secret).reduce());
        let owner_pubkey = ec::mul_g(&owner_u)?;

        let mut pad_msg = Zeroizing::new([0u8; 40]);
        pad_msg[..32].copy_from_slice(&key.0);
        pad_msg[32..].copy_from_slice(b"pad_seed");
        let pad_seed = sha256_bytes(&*pad_msg);

        let (shared, bank0_priv, bank1_priv) =
            derive_dual_bank_scalars(&key.0, layout.shared_count(), layout.k_private)?;

        // Check windows for BOTH banks independently against d = 59, wiping temporaries on drop.
        let mut b0 = Zeroizing::new(Vec::with_capacity(N_POOL));
        b0.extend_from_slice(&shared);
        b0.extend_from_slice(&bank0_priv);
        check_windows(&b0, 59)?;
        let mut b1 = Zeroizing::new(Vec::with_capacity(N_POOL));
        b1.extend_from_slice(&shared);
        b1.extend_from_slice(&bank1_priv);
        check_windows(&b1, 59)?;

        let com_of = |s: &U256| -> [u8; 20] {
            let mut sig = Zeroizing::new([0u8; ec::DER_MAX]);
            let n = ec::der_into(&R, s, layout.sighash_type, &mut sig);
            hash160(sig.get(..n).unwrap_or_default())
        };
        let shared_coms: Vec<[u8; 20]> = shared.iter().map(com_of).collect();
        let bank0_coms: Vec<[u8; 20]> = bank0_priv.iter().map(com_of).collect();
        let bank1_coms: Vec<[u8; 20]> = bank1_priv.iter().map(com_of).collect();

        let public = TagsV2Public::for_layout(
            layout,
            shared_coms,
            bank0_coms,
            bank1_coms,
            owner_pubkey,
            &pad_seed,
        )?;
        Ok(Self {
            public,
            owner_sk: owner_secret,
            shared,
            bank0_priv,
            bank1_priv,
        })
    }

    /// Public script, commitments, and layout.
    pub fn public(&self) -> &TagsV2Public {
        &self.public
    }

    /// The P2WSH output a funding may pay, checked independently of `build_script` by rebuilding the
    /// script via [`crate::proven::tags_v2_script`] and verifying byte-for-byte equality with
    /// `self.public.script`.
    pub fn proven_script_pubkey(&self) -> Result<[u8; 34], QsbError> {
        let rebuilt = crate::proven::tags_v2_script(
            &self.public.shared_coms,
            &self.public.bank0_coms,
            &self.public.bank1_coms,
            &self.public.pubkey,
            &self.public.layout.d,
            self.public.layout.pad_bytes,
            &self.public.pad_seed,
        )?;
        if rebuilt != self.public.script {
            return Err(QsbError::Setup(
                "tags-80-v2 witness script does not match its proven script".into(),
            ));
        }
        Ok(crate::proven::p2wsh(&rebuilt))
    }

    /// Active pool of `N = 114` scalars for the selected bank (`true` = `IF` / Bank 0, `false` = `ELSE` / Bank 1),
    /// wiped on drop.
    pub fn bank_scalars(&self, branch_if: bool) -> Zeroizing<Vec<U256>> {
        let mut out = Zeroizing::new(Vec::with_capacity(N_POOL));
        out.extend_from_slice(&self.shared);
        if branch_if {
            out.extend_from_slice(&self.bank0_priv);
        } else {
            out.extend_from_slice(&self.bank1_priv);
        }
        out
    }

    /// Combined scalar union (`shared ∪ bank0_priv ∪ bank1_priv`) for hot-pair GPU/CPU filtering,
    /// wiped on drop.
    pub fn all_scalars(&self) -> Zeroizing<Vec<U256>> {
        let mut out = Zeroizing::new(Vec::with_capacity(N_POOL + self.public.layout.k_private));
        out.extend_from_slice(&self.shared);
        out.extend_from_slice(&self.bank0_priv);
        out.extend_from_slice(&self.bank1_priv);
        out
    }

    /// Compute the 9 BIP-143 digests `D_0 .. D_8` for `tx` input `input_idx`.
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

    /// Check whether `tx` + `input_idx` + `amount` satisfies all 8 gates, schedule, strict cross-bank
    /// `has_private`, and `mu = 1` for either bank (or a forced bank), returning the solution if found.
    pub fn match_tx(
        &self,
        tx: &Transaction,
        input_idx: usize,
        amount: u64,
        force_branch: Option<bool>,
    ) -> Result<Option<TagsV2Solution>, QsbError> {
        let digs = self.digests(tx, input_idx, amount)?;
        let z_hub = &digs[H_GATES];
        let mut bounds_arr = [(U256::ZERO, U256::ZERO); H_GATES];
        for (i, slot) in bounds_arr.iter_mut().enumerate() {
            *slot = bounds(self.public.layout.d[i])?;
        }
        let n_shared = self.public.layout.shared_count();
        for branch_if in [true, false] {
            if force_branch.is_some_and(|b| b != branch_if) {
                continue;
            }
            let bank = self.bank_scalars(branch_if);
            let tbl = Zeroizing::new(signed_table(&bank));
            let mut entries = [0usize; H_GATES];
            let mut signs = [0i8; H_GATES];
            let mut used_mask = 0u128;
            let mut ok = true;
            for g in 0..H_GATES {
                let gap = predicate::distance(z_hub, &digs[g]);
                let Some(id) = lookup(&tbl, &gap, &bounds_arr[g].0, &bounds_arr[g].1) else {
                    ok = false;
                    break;
                };
                let (ent, sgn) = id_parts(id);
                if (used_mask >> ent) & 1 != 0 {
                    ok = false;
                    break;
                }
                used_mask |= 1u128 << ent;
                entries[g] = ent;
                signs[g] = sgn;
            }
            if !ok {
                continue;
            }
            let Some((tags, w_nums)) = eval_schedule(&entries) else {
                continue;
            };
            if !has_private(&entries, &tags, n_shared) {
                continue;
            }
            if !branch_is_canonical(&entries, branch_if, n_shared) {
                continue;
            }
            if arrangements_cap2(&entries, &tags) != 1 {
                continue;
            }
            return Ok(Some(TagsV2Solution {
                branch_if,
                entries,
                signs,
                tags,
                w_nums,
            }));
        }
        Ok(None)
    }

    /// Assemble the 49-item P2WSH witness for `tx` input `input_idx` (works for both `0x01` single-input
    /// and `0x81` multi-input consolidation).
    pub fn assemble_witness(
        &self,
        tx: &Transaction,
        input_idx: usize,
        amount: u64,
        sol: &TagsV2Solution,
    ) -> Result<Witness, QsbError> {
        let (w_nums, tags) = check_disclosure(&self.public.layout, &sol.entries, sol.branch_if)
            .map_err(|e| QsbError::Solution(e.to_string()))?;
        if tags != sol.tags || w_nums != sol.w_nums {
            return Err(QsbError::Solution(
                "tags-v2 solution tags/numbers do not match schedule".into(),
            ));
        }

        let bank = self.bank_scalars(sol.branch_if);
        let digs = self.digests(tx, input_idx, amount)?;
        let z_hub = &digs[H_GATES];
        let sh = self.public.layout.sighash_type;

        let mut sigmas: Vec<Zeroizing<Vec<u8>>> = Vec::with_capacity(H_GATES);
        let mut ts: Vec<Vec<u8>> = Vec::with_capacity(H_GATES);
        let mut a_keys: Vec<[u8; 33]> = Vec::with_capacity(H_GATES);
        let mut b_keys: Vec<[u8; 33]> = Vec::with_capacity(H_GATES);

        for (i, &z_gate) in digs.iter().take(H_GATES).enumerate() {
            let s = bank
                .get(sol.entries[i])
                .ok_or_else(|| QsbError::Solution("tags-v2 entry out of range".into()))?;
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
            let s = bank
                .get(t_idx)
                .ok_or_else(|| QsbError::Solution("tags-v2 tag out of range".into()))?;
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
        // W[0..5]
        w.push(&*sigmas[7]);
        w.push(b_keys[7]);
        w.push(&*sigmas[6]);
        w.push(b_keys[6]);
        w.push(&*sigmas[5]);
        w.push(b_keys[5]);
        // W[6]: dummy ""
        w.push([]);
        // W[7..11]: Sigma_4..Sigma_0
        for i in (0..5).rev() {
            w.push(&*sigmas[i]);
        }
        // W[12..18]: T_0..T_6
        for t in &ts[..7] {
            w.push(t);
        }
        // W[19]: m = 12
        w.push(encode_num(12));
        // W[20..24]: B_4..B_0
        for i in (0..5).rev() {
            w.push(b_keys[i]);
        }
        // W[25..29]: A_0..A_4
        for a in &a_keys[..5] {
            w.push(a);
        }
        // W[30..33]: tag_3..tag_0 (4 slots deeper than pool boundary to prevent pool-boundary swap)
        for j in (0..G_TAGS).rev() {
            w.push(*tag_bytes[j]);
        }
        // W[34..35]: A_5, A_6
        for a in &a_keys[5..7] {
            w.push(a);
        }
        // W[36..37]: T_7, A_7
        w.push(&ts[7]);
        w.push(a_keys[7]);
        // W[38..45]: witness numbers Idx(7)..Idx(0)
        for i in (0..H_GATES).rev() {
            w.push(encode_num(i64::try_from(w_nums[i]).unwrap_or(0)));
        }
        // W[46]: branch selector (MINIMALIF: [0x01] for IF, [] for ELSE)
        if sol.branch_if {
            w.push([0x01]);
        } else {
            w.push([]);
        }
        // W[47]: owner_sig
        w.push(&owner_sig);
        // W[48]: witnessScript
        w.push(&self.public.script);

        Ok(w)
    }

    /// Assemble a single-input spend transaction and pass it through the consensus + standardness gate
    /// ([`crate::gate::verify_tags_v2_as`]) before returning it.
    pub fn assemble_as(
        &self,
        tx: &Transaction,
        funding: &Funding,
        sol: &TagsV2Solution,
        mode: SpendMode,
    ) -> Result<Transaction, QsbError> {
        let mut signed = tx.clone();
        let witness = self.assemble_witness(&signed, 0, funding.amount(), sol)?;
        let input = signed
            .input
            .first_mut()
            .ok_or_else(|| QsbError::Shape("no input".into()))?;
        input.witness = witness;
        crate::gate::verify_tags_v2_as(&self.public, funding, &signed, mode)?;
        Ok(signed)
    }

    /// Assemble a `fresh` single-input spend and pass it through the gate.
    pub fn assemble(
        &self,
        tx: &Transaction,
        funding: &Funding,
        sol: &TagsV2Solution,
    ) -> Result<Transaction, QsbError> {
        self.assemble_as(tx, funding, sol, SpendMode::Fresh)
    }
}

/// `(T DER signature, A compressed pubkey, B compressed pubkey)` produced by the PQSB predicate.
pub type PredicateItems = (Vec<u8>, [u8; 33], [u8; 33]);

/// Same as `predicate::items`, generalized to arbitrary `sighash_type` (`0x01` or `0x81`).
pub fn predicate_items_sighash(
    z0: &[u8; 32],
    z1: &[u8; 32],
    s: &U256,
    e: i8,
    sighash_type: u8,
) -> Result<Option<PredicateItems>, QsbError> {
    if !predicate::is_sign(e) {
        return Err(QsbError::Solution(format!("{e} is not a sign")));
    }
    let es = Zeroizing::new(if e == 1 { *s } else { s.neg_mod() });
    let t = Zeroizing::new(predicate::distance(z0, z1).add_mod(&es));
    let c = Zeroizing::new(es.mul_mod(&predicate::k_half()));
    let rinv = predicate::r_inv();
    let (z0n, z1n) = (
        U256::from_be_bytes(z0).reduce(),
        U256::from_be_bytes(z1).reduce(),
    );
    let a = Zeroizing::new(c.sub_mod(&z1n).mul_mod(&rinv));
    let b = Zeroizing::new(c.neg_mod().sub_mod(&z0n).mul_mod(&rinv));
    if a.is_zero() || b.is_zero() {
        return Ok(None);
    }
    Ok(Some((
        ec::der(&R, &predicate::fold(&t), sighash_type),
        ec::mul_g(&a)?,
        ec::mul_g(&b)?,
    )))
}

#[inline]
fn select_bit(mut x: u64, mut k: usize) -> usize {
    while k > 0 {
        x &= x - 1;
        k -= 1;
    }
    x.trailing_zeros() as usize
}

/// Evaluate the deferred post-tag `g = 4` schedule `Opt2212f` (`[2, 2+1, 2, f]`) on gate-indexed openings
/// `entries[0..8]` in pool `0..114`. Returns `(tags[0..4], w_nums[0..8])`.
pub fn eval_schedule(entries: &[usize; H_GATES]) -> Option<([usize; G_TAGS], [usize; H_GATES])> {
    let mut mask: u128 = (1u128 << N_POOL) - 1;
    let mut plen = N_POOL;

    let take_elem = |mask: &mut u128, plen: &mut usize, elem: usize| -> Option<usize> {
        if elem >= N_POOL || (*mask >> elem) & 1 == 0 {
            return None;
        }
        let r = (*mask & ((1u128 << elem) - 1)).count_ones() as usize;
        *mask &= !(1u128 << elem);
        *plen -= 1;
        Some(r)
    };
    let take_rank = |mask: &mut u128, plen: &mut usize, r: i64| -> Option<usize> {
        let r = usize::try_from(r).ok()?;
        if r >= *plen {
            return None;
        }
        let lo = u64::try_from(*mask & u128::from(u64::MAX)).unwrap_or(0);
        let lc = lo.count_ones() as usize;
        let e = if r < lc {
            select_bit(lo, r)
        } else {
            64 + select_bit((*mask >> 64) as u64, r - lc)
        };
        *mask &= !(1u128 << e);
        *plen -= 1;
        Some(e)
    };

    let mut w = [0usize; H_GATES];
    let mut tags = [0usize; G_TAGS];

    // Pair 0 (ab = 0): Idx(0)->gate 0, Idx(1)->gate 1
    let r1 = take_elem(&mut mask, &mut plen, entries[1])?;
    let w1 = r1 + 3;
    let r0 = take_elem(&mut mask, &mut plen, entries[0])?;
    let w0 = r0 + 2;
    w[0] = w0;
    w[1] = w1;
    let ta = i64::try_from(w0.abs_diff(w1)).ok()?;

    // Fused 2+1 (ab = 1): Idx(2)->gate 2, Idx(3)->gate 3, Idx(4)->gate 4
    let r4 = take_elem(&mut mask, &mut plen, entries[4])?;
    let w4 = r4 + 6;
    let r3 = take_elem(&mut mask, &mut plen, entries[3])?;
    let w3 = r3 + 5;
    let r2 = take_elem(&mut mask, &mut plen, entries[2])?;
    let w2 = r2 + 4;
    w[2] = w2;
    w[3] = w3;
    w[4] = w4;
    tags[0] = take_rank(&mut mask, &mut plen, i64::try_from(w4).ok()? - 3)?;
    let tb = i64::try_from(w2.abs_diff(w3)).ok()?;

    // Pair 2 (ab = 2): Idx(5)->gate 5, Idx(6)->gate 6
    let r6 = take_elem(&mut mask, &mut plen, entries[6])?;
    let w6 = r6 + 5;
    let r5 = take_elem(&mut mask, &mut plen, entries[5])?;
    let w5 = r5 + 4;
    w[5] = w5;
    w[6] = w6;
    let tc = i64::try_from(w5.abs_diff(w6)).ok()?;

    // Free (ab = 3): Idx(7)->gate 7
    let r7 = take_elem(&mut mask, &mut plen, entries[7])?;
    w[7] = r7 + 3;

    // Deferred tags: tc (ab = 2), tb (ab = 1), ta (ab = 0)
    tags[1] = take_rank(&mut mask, &mut plen, tc - 2)?;
    tags[2] = take_rank(&mut mask, &mut plen, tb - 1)?;
    tags[3] = take_rank(&mut mask, &mut plen, ta)?;

    Some((tags, w))
}

/// Inverse of [`eval_schedule`]: recover the 8 pool entries and 4 tags from witness numbers `w_nums[0..8]`
/// (as carried in `W[38..45]`), simulating the script's exact `OP_ROLL` sequence on `0..114`.
pub fn entries_of(w_nums: &[usize; H_GATES]) -> Option<([usize; H_GATES], [usize; G_TAGS])> {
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

    // Pair 0: roll gate 1 (ab+3), gate 0 (ab+2)
    entries[1] = take_at(&mut pool, wi(1)? - 3)?;
    entries[0] = take_at(&mut pool, wi(0)? - 2)?;
    let ta = i64::try_from(w_nums[0].abs_diff(w_nums[1])).ok()?;

    // Fused 2+1: roll gate 4 (ab+5=6), gate 3 (5), gate 2 (4), tag 0 (w4 - 3)
    entries[4] = take_at(&mut pool, wi(4)? - 6)?;
    entries[3] = take_at(&mut pool, wi(3)? - 5)?;
    entries[2] = take_at(&mut pool, wi(2)? - 4)?;
    tags[0] = take_at(&mut pool, wi(4)? - 3)?;
    let tb = i64::try_from(w_nums[2].abs_diff(w_nums[3])).ok()?;

    // Pair 2: roll gate 6 (5), gate 5 (4)
    entries[6] = take_at(&mut pool, wi(6)? - 5)?;
    entries[5] = take_at(&mut pool, wi(5)? - 4)?;
    let tc = i64::try_from(w_nums[5].abs_diff(w_nums[6])).ok()?;

    // Free: roll gate 7 (3)
    entries[7] = take_at(&mut pool, wi(7)? - 3)?;

    // Deferred tags: tc - 2, tb - 1, ta
    tags[1] = take_at(&mut pool, tc - 2)?;
    tags[2] = take_at(&mut pool, tb - 1)?;
    tags[3] = take_at(&mut pool, ta)?;

    Some((entries, tags))
}

/// Strict cross-bank `mu_total = 1` check: require at least one opened entry or revealed tag to lie in the
/// private region `n_shared..N_POOL`, so the unexecuted branch cannot be replayed.
pub fn has_private(entries: &[usize], tags: &[usize], n_shared: usize) -> bool {
    entries
        .iter()
        .chain(tags.iter())
        .any(|&idx| idx >= n_shared)
}

/// Exact arrangement counter `mu` (capped at 2) over ALL `8! = 40,320` permutations of `entries` for `Opt2212f`.
#[allow(
    clippy::too_many_lines,
    reason = "unrolled 8! permutation enumeration with early pruning for exact mu <= 2"
)]
pub fn arrangements_cap2(entries: &[usize; H_GATES], tags: &[usize; G_TAGS]) -> u32 {
    if entries.iter().chain(tags.iter()).any(|&idx| idx >= N_POOL) {
        return 0;
    }
    let mut tag_mask = 0u128;
    for &t in tags {
        tag_mask |= 1u128 << t;
    }
    if tag_mask.count_ones() != 4 {
        return 0;
    }
    let full = (1u128 << N_POOL) - 1;
    let mut found = 0u32;

    let take_e = |mask: u128, e: usize| -> Option<(usize, u128)> {
        if (mask >> e) & 1 == 0 {
            return None;
        }
        let r = (mask & ((1u128 << e) - 1)).count_ones() as usize;
        Some((r, mask & !(1u128 << e)))
    };
    let take_t = |mask: u128, plen: usize, r: i64, rt: u128| -> Option<(u128, u128)> {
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
        if (rt >> e) & 1 == 0 {
            return None;
        }
        Some((mask & !(1u128 << e), rt & !(1u128 << e)))
    };

    for (i1, &e1) in entries.iter().enumerate() {
        let Some((r1, m1)) = take_e(full, e1) else {
            continue;
        };
        let w1 = i64::try_from(r1 + 3).unwrap_or(0);
        let u1 = 1u8 << i1;
        for (i0, &e0) in entries.iter().enumerate() {
            if (u1 >> i0) & 1 != 0 {
                continue;
            }
            let Some((r0, m2)) = take_e(m1, e0) else {
                continue;
            };
            let ta = (i64::try_from(r0 + 2).unwrap_or(0) - w1).abs();
            let u2 = u1 | (1 << i0);
            for (i4, &e4) in entries.iter().enumerate() {
                if (u2 >> i4) & 1 != 0 {
                    continue;
                }
                let Some((r4, m3)) = take_e(m2, e4) else {
                    continue;
                };
                let w4 = i64::try_from(r4 + 6).unwrap_or(0);
                let u3 = u2 | (1 << i4);
                for (i3, &e3) in entries.iter().enumerate() {
                    if (u3 >> i3) & 1 != 0 {
                        continue;
                    }
                    let Some((r3, m4)) = take_e(m3, e3) else {
                        continue;
                    };
                    let w3 = i64::try_from(r3 + 5).unwrap_or(0);
                    let u4 = u3 | (1 << i3);
                    for (i2, &e2) in entries.iter().enumerate() {
                        if (u4 >> i2) & 1 != 0 {
                            continue;
                        }
                        let Some((r2, m5)) = take_e(m4, e2) else {
                            continue;
                        };
                        let w2 = i64::try_from(r2 + 4).unwrap_or(0);
                        let Some((m6, rt1)) = take_t(m5, N_POOL - 5, w4 - 3, tag_mask) else {
                            continue;
                        };
                        let tb = (w2 - w3).abs();
                        let u5 = u4 | (1 << i2);
                        for (i6, &e6) in entries.iter().enumerate() {
                            if (u5 >> i6) & 1 != 0 {
                                continue;
                            }
                            let Some((r6, m7)) = take_e(m6, e6) else {
                                continue;
                            };
                            let w6 = i64::try_from(r6 + 5).unwrap_or(0);
                            let u6 = u5 | (1 << i6);
                            for (i5, &e5) in entries.iter().enumerate() {
                                if (u6 >> i5) & 1 != 0 {
                                    continue;
                                }
                                let Some((r5, m8)) = take_e(m7, e5) else {
                                    continue;
                                };
                                let tc = (i64::try_from(r5 + 4).unwrap_or(0) - w6).abs();
                                let u7 = u6 | (1 << i5);
                                let i7 = (!u7).trailing_zeros() as usize;
                                let Some((_, m9)) = take_e(m8, entries[i7]) else {
                                    continue;
                                };
                                let Some((m10, rt2)) = take_t(m9, N_POOL - 9, tc - 2, rt1) else {
                                    continue;
                                };
                                let Some((m11, rt3)) = take_t(m10, N_POOL - 10, tb - 1, rt2) else {
                                    continue;
                                };
                                let Some((_, rt4)) = take_t(m11, N_POOL - 11, ta, rt3) else {
                                    continue;
                                };
                                if rt4 == 0 {
                                    found += 1;
                                    if found >= 2 {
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
    found
}

/// Whether `branch_if` is canonical for `entries`: when every gate entry lies in the shared
/// prefix (`< n_shared`, so only a tag is private), Bank 0 (`branch_if == true`) is the single
/// canonical branch so one `(entries, signs)` selection cannot assemble under two banks.
pub fn branch_is_canonical(entries: &[usize; H_GATES], branch_if: bool, n_shared: usize) -> bool {
    branch_if || entries.iter().any(|&e| e >= n_shared)
}

/// Release-gate disclosure check for `tags-80-v2`: verifies 8 distinct pool entries in `0..114`, valid
/// `Opt2212f` tag schedule, strict cross-bank `has_private`, canonical branch selection, and exact
/// `mu == 1`. Returns `(w_nums, tags)`.
pub fn check_disclosure(
    layout: &TagsV2Layout,
    entries: &[usize],
    branch_if: bool,
) -> Result<([usize; H_GATES], [usize; G_TAGS]), QsbError> {
    let arr: [usize; H_GATES] = entries
        .try_into()
        .map_err(|_| QsbError::Gate("tags-v2 expects 8 entries".into()))?;
    let mut seen = 0u128;
    for &e in &arr {
        if e >= N_POOL || (seen >> e) & 1 != 0 {
            return Err(QsbError::Gate(
                "tags-v2 entries out of range or repeated".into(),
            ));
        }
        seen |= 1u128 << e;
    }
    let (tags, w_nums) =
        eval_schedule(&arr).ok_or_else(|| QsbError::Gate("tags-v2 schedule failed".into()))?;
    if !has_private(&arr, &tags, layout.shared_count()) {
        return Err(QsbError::Gate(
            "tags-v2 selection has no private bank entry or tag".into(),
        ));
    }
    if !branch_is_canonical(&arr, branch_if, layout.shared_count()) {
        return Err(QsbError::Gate(
            "tags-v2 all-shared-entries selection must use canonical branch 0".into(),
        ));
    }
    if arrangements_cap2(&arr, &tags) != 1 {
        return Err(QsbError::Gate(
            "tags-v2 selection does not leave exactly one arrangement".into(),
        ));
    }
    Ok((w_nums, tags))
}

/// Standardness bounds check helper for a `tags-80-v2` witness (excluding `witnessScript`).
pub(crate) fn check_witness_standard(script: &[u8], items: &[&[u8]]) -> Result<(), QsbError> {
    if script.len() > MAX_STANDARD_P2WSH_SCRIPT
        || items.len() > MAX_STANDARD_P2WSH_ITEMS
        || items.iter().any(|x| x.len() > MAX_STANDARD_P2WSH_ITEM)
    {
        return Err(QsbError::Gate("the witness is not standard".into()));
    }
    if items.len() != WITNESS_STACK_ITEMS {
        return Err(QsbError::Gate(format!(
            "tags-v2 witness has {} items, expected {WITNESS_STACK_ITEMS}",
            items.len()
        )));
    }
    Ok(())
}

// ================================================================================================
// Native Search (Mode-5 `nLockTime` & `0x81` `nSequence` consolidation)
// ================================================================================================

/// Mode of the 4-byte hot-loop grind for `TagsV2Lock`.
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GrindSlot {
    /// Mode-5 `two-level`: `nLockTime` at `pre.len() - 8`, 32-byte `OP_RETURN` epoch salt mutated per epoch.
    Mode5LockTime,
    /// `0x81` (`SIGHASH_ALL | ANYONECANPAY`): `nSequence_j = 0x8000_0000 | k` at `pre.len() - 44`, zero `OP_RETURN`.
    AnyoneCanPaySequence,
}

/// Result of a `TagsV2Lock` search.
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
#[derive(Debug, Clone)]
pub struct TagsV2Found {
    pub tx: Transaction,
    pub k: u64,
    pub sol: TagsV2Solution,
}

#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
pub(crate) enum Fast4 {
    #[cfg(target_arch = "x86_64")]
    X86(crate::fast_x86::X86EpochFast),
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    Arm(crate::fast_arm::ArmFast),
    Portable(crate::fast::EpochFast),
}

#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
impl Fast4 {
    pub(crate) fn from_preimage(pre: &[u8], slot_off: usize) -> Option<Self> {
        #[cfg(target_arch = "x86_64")]
        if crate::sha256::backend() == crate::sha256::Backend::ShaNi {
            if let Some(xf) = crate::fast_x86::X86EpochFast::from_preimage_4byte(pre, slot_off) {
                return Some(Self::X86(xf));
            }
        }
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        if crate::sha256::backend() == crate::sha256::Backend::ArmSha2 {
            if let Some(af) = crate::fast_arm::ArmFast::from_preimage_4byte(pre, slot_off) {
                return Some(Self::Arm(af));
            }
        }
        crate::fast::EpochFast::from_preimage_4byte(pre, slot_off).map(Self::Portable)
    }

    pub(crate) fn digest_one(&self, val_le: [u8; 4]) -> [u8; 32] {
        match self {
            #[cfg(target_arch = "x86_64")]
            Self::X86(x) => {
                // SAFETY: X86 variant is only constructed after backend() confirmed ShaNi.
                #[allow(
                    unsafe_code,
                    reason = "x86-64 SHA-NI fast path; backend() confirmed ShaNi"
                )]
                unsafe {
                    x.digest_one(val_le)
                }
            }
            #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
            Self::Arm(a) => {
                // SAFETY: Arm variant is only constructed after backend() confirmed ArmSha2.
                #[allow(
                    unsafe_code,
                    reason = "ARMv8 SHA-256 fast path; backend() confirmed ArmSha2"
                )]
                unsafe {
                    a.digest_one(val_le)
                }
            }
            Self::Portable(p) => p.digest(val_le),
        }
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "mirrors X86EpochFast::scan_pair_4byte for hot-loop star-pair scanning"
    )]
    pub(crate) fn scan_pair<F>(
        d_tight: &Self,
        d_hub: &Self,
        filter: &crate::fast::Filter,
        stage2: Option<(&crate::fast::Stage2, u32)>,
        sec_gate: Option<(&Self, u32)>,
        xor_mask: u32,
        or_mask: u32,
        a: u64,
        b: u64,
        best_k: &std::sync::atomic::AtomicU64,
        on_hit: F,
    ) -> u64
    where
        F: FnMut(u64, [u8; 4], [u8; 32], [u8; 32]) -> bool,
    {
        match (d_tight, d_hub) {
            #[cfg(target_arch = "x86_64")]
            (Self::X86(t), Self::X86(h)) => {
                let sec = match sec_gate {
                    Some((Self::X86(s), r)) => Some((s, r)),
                    _ => None,
                };
                // SAFETY: X86 variant is only constructed after backend() confirmed ShaNi.
                #[allow(
                    unsafe_code,
                    reason = "x86-64 SHA-NI fast path; backend() confirmed ShaNi"
                )]
                unsafe {
                    crate::fast_x86::X86EpochFast::scan_pair_4byte(
                        t, h, filter, stage2, sec, xor_mask, or_mask, a, b, best_k, on_hit,
                    )
                }
            }
            #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
            (Self::Arm(t), Self::Arm(h)) => {
                let sec = match sec_gate {
                    Some((Self::Arm(s), r)) => Some((s, r)),
                    _ => None,
                };
                // SAFETY: Arm variant is only constructed after backend() confirmed ArmSha2.
                #[allow(
                    unsafe_code,
                    reason = "ARMv8 SHA-256 fast path; backend() confirmed ArmSha2"
                )]
                unsafe {
                    crate::fast_arm::ArmFast::scan_pair_4byte(
                        t, h, filter, stage2, sec, xor_mask, or_mask, a, b, best_k, on_hit,
                    )
                }
            }
            (Self::Portable(t), Self::Portable(h)) => {
                let sec = match sec_gate {
                    Some((Self::Portable(s), r)) => Some((s, r)),
                    _ => None,
                };
                crate::fast::EpochFast::scan_pair_4byte(
                    t, h, filter, stage2, sec, xor_mask, or_mask, a, b, best_k, on_hit,
                )
            }
            #[cfg(any(
                target_arch = "x86_64",
                all(target_arch = "aarch64", target_endian = "little")
            ))]
            _ => {
                use std::sync::atomic::Ordering;
                let mut on_hit = on_hit;
                let mut b = b;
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
                    let val_le =
                        ((u32::try_from(k).unwrap_or(u32::MAX) ^ xor_mask) | or_mask).to_le_bytes();
                    let zt = d_tight.digest_one(val_le);
                    let zh = d_hub.digest_one(val_le);
                    scanned += 1;
                    let hub_top = u32::from_be_bytes([zh[0], zh[1], zh[2], zh[3]]);
                    let tight_top = u32::from_be_bytes([zt[0], zt[1], zt[2], zt[3]]);
                    if filter.pass_top32(hub_top, tight_top) {
                        if let Some((s2, rad0)) = stage2 {
                            if !s2.pass(rad0, hub_top, tight_top) {
                                k = k.saturating_add(1);
                                continue;
                            }
                            if let Some((d_sec, rad1)) = sec_gate {
                                let zs = d_sec.digest_one(val_le);
                                let sec_top = u32::from_be_bytes([zs[0], zs[1], zs[2], zs[3]]);
                                if !s2.pass(rad1, hub_top, sec_top) {
                                    k = k.saturating_add(1);
                                    continue;
                                }
                            }
                        }
                        if on_hit(k, val_le, zt, zh) {
                            return scanned;
                        }
                    }
                    k = k.saturating_add(1);
                }
                scanned
            }
        }
    }
}

#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
type SecCache = (usize, [u8; 32], Option<u32>, Option<u32>);

/// Multi-threaded Mode-5 (`nLockTime` at `pre.len() - 8`) or `0x81` (`nSequence` at `pre.len() - 44`)
/// grinder for `TagsV2Lock`. Uses 2-lane register-resident SHA-NI on x86-64 and 4-lane `EpochFast` elsewhere,
/// returning the deterministic lowest-`k` solution across threads.
///
/// Pass `force_branch = Some(true)` (IF only) or `Some(false)` (ELSE only) to restrict to one bank.
///
/// Epoch limits:
/// - `Mode5LockTime`: requires `sighash_type == 0x01`, all inputs final (`Sequence::MAX`), and a trailing
///   0-sat 34-byte `OP_RETURN <32 B>` salt output; re-salts every `EpochWidth::Bits24` (`2^24`) tries.
/// - `AnyoneCanPaySequence` with a trailing 0-sat 34-byte `OP_RETURN <32 B>` salt output: requires
///   `sighash_type == 0x81` and `lock_time == 0`; re-salts across multiple epochs capped at
///   `EpochWidth::Bits24` (`2^24`) tries per epoch to match the proven two-level width.
/// - `AnyoneCanPaySequence` without a trailing `OP_RETURN` (single-epoch non-resalted `0x81`, e.g.,
///   zero-`OP_RETURN` multi-input consolidation): searches a single epoch of up to `2^31` `nSequence`
///   values (`0x8000_0000 | k`) without mutating outputs; this single-epoch range is outside the
///   multi-epoch `B = 2^24` re-salted bound.
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
#[allow(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "multi-threaded hot-loop grinder keeps per-epoch state and dual-bank verification inline"
)]
pub fn grind(
    lock: &TagsV2Lock,
    base_tx: &Transaction,
    input_idx: usize,
    amount: u64,
    search_seed: &[u8; 32],
    slot_mode: GrindSlot,
    force_branch: Option<bool>,
    control: &crate::search::Control,
    threads: usize,
) -> Result<TagsV2Found, QsbError> {
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::Mutex;

    let layout = &lock.public.layout;
    if input_idx >= base_tx.input.len() {
        return Err(QsbError::Shape("input_idx out of bounds".into()));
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
        }
    }
    let n_shared = layout.shared_count();
    let bank0_scalars = lock.bank_scalars(true);
    let bank1_scalars = lock.bank_scalars(false);

    let mut filter_scalars = Zeroizing::new(Vec::with_capacity(N_POOL + layout.k_private));
    filter_scalars.extend_from_slice(&lock.shared);
    if force_branch != Some(false) {
        filter_scalars.extend_from_slice(&lock.bank0_priv);
    }
    if force_branch != Some(true) {
        filter_scalars.extend_from_slice(&lock.bank1_priv);
    }
    let filter_table = Zeroizing::new(signed_table(&filter_scalars));
    let mut filter_keys = Zeroizing::new(Vec::with_capacity(filter_table.len()));
    for (k, _) in filter_table.iter() {
        filter_keys.push(*k);
    }

    let b0_table = Zeroizing::new(signed_table(&bank0_scalars));
    let b1_table = Zeroizing::new(signed_table(&bank1_scalars));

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
    let mode5_width = crate::spend::EpochWidth::for_kind(crate::kind::LockKind::Tags80V2);
    let (max_epochs, epoch_shift) = match slot_mode {
        GrindSlot::Mode5LockTime => (1024u64, u32::from(mode5_width.bits())),
        GrindSlot::AnyoneCanPaySequence if has_salt => (1024u64, u32::from(mode5_width.bits())),
        GrindSlot::AnyoneCanPaySequence => (1u64, 31u32),
    };
    for epoch in 0u64..max_epochs {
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
                    1u64 << 31
                };
                // Keep `tx_ep.lock_time = base_tx.lock_time` unchanged so multi-input 0x81 consolidation
                // signs the exact shared transaction locktime across all inputs.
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
            let pre = crate::tx::bip143_preimage(
                &tx_ep,
                input_idx,
                code,
                amount,
                u32::from(layout.sighash_type),
            )?;
            let f4 = Fast4::from_preimage(&pre, pre.len() - slot_from_end)
                .ok_or_else(|| QsbError::Setup("Fast4 build failed".into()))?;
            fasts.push(f4);
        }

        let best_k = AtomicU64::new(u64::MAX);
        let winner: Mutex<Option<(u64, u32, TagsV2Solution)>> = Mutex::new(None);
        let chunk_size = 1u64 << 18;
        let next_chunk = AtomicU64::new(0);

        std::thread::scope(|scope| {
            for _ in 0..threads {
                let fasts_ref = &fasts;
                let filter_ref = &first_filter;
                let stage2_ref = stage2.as_ref().map(|s| (s, rad0));
                let sec_gate_ref = second_g.zip(rad1).map(|(sg, r)| (&fasts[sg], r));
                let b0_ref = &b0_table;
                let b1_ref = &b1_table;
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
                                let hit0 = if force_branch == Some(false) {
                                    None
                                } else {
                                    lookup(b0_ref, &d_tight, &tight_a, &tight_l)
                                };
                                let hit1 = if force_branch == Some(true) {
                                    None
                                } else {
                                    lookup(b1_ref, &d_tight, &tight_a, &tight_l)
                                };
                                if hit0.is_none() && hit1.is_none() {
                                    return false;
                                }

                                let mut sec_cache: Option<SecCache> = None;
                                if let Some(sg) = second_g {
                                    let z_sec = fasts_ref[sg].digest_one(val_le);
                                    let d_sec = predicate::distance(&z_hub, &z_sec);
                                    let (sa, sl) = bounds_arr[sg];
                                    let s0 = hit0.and_then(|_| lookup(b0_ref, &d_sec, &sa, &sl));
                                    let s1 = hit1.and_then(|_| lookup(b1_ref, &d_sec, &sa, &sl));
                                    if s0.is_none() && s1.is_none() {
                                        return false;
                                    }
                                    sec_cache = Some((sg, z_sec, s0, s1));
                                }

                                let mut all_z = [[0u8; 32]; H_GATES];
                                all_z[tight_g] = z_tight;
                                let mut computed = 1u8 << tight_g;
                                if let Some((sg, zs, _, _)) = sec_cache {
                                    all_z[sg] = zs;
                                    computed |= 1u8 << sg;
                                }

                                for (branch_if, tbl, t_hit) in
                                    [(true, b0_ref, hit0), (false, b1_ref, hit1)]
                                {
                                    let Some(tid) = t_hit else { continue };
                                    if let Some((_, _, s0, s1)) = sec_cache {
                                        if (branch_if && s0.is_none())
                                            || (!branch_if && s1.is_none())
                                        {
                                            continue;
                                        }
                                    }
                                    let mut entries = [0usize; H_GATES];
                                    let mut signs = [0i8; H_GATES];
                                    let (te, ts) = id_parts(tid);
                                    entries[tight_g] = te;
                                    signs[tight_g] = ts;
                                    let mut seen_mask = 1u128 << te;
                                    let mut ok_bank = true;
                                    for g in 0..H_GATES {
                                        if g == tight_g {
                                            continue;
                                        }
                                        let hid = match sec_cache {
                                            Some((sg, _, s0, s1)) if g == sg => {
                                                if branch_if {
                                                    s0
                                                } else {
                                                    s1
                                                }
                                            }
                                            _ => {
                                                if (computed >> g) & 1 == 0 {
                                                    all_z[g] = fasts_ref[g].digest_one(val_le);
                                                    computed |= 1u8 << g;
                                                }
                                                let dist = predicate::distance(&z_hub, &all_z[g]);
                                                lookup(
                                                    tbl,
                                                    &dist,
                                                    &bounds_arr[g].0,
                                                    &bounds_arr[g].1,
                                                )
                                            }
                                        };
                                        let Some(id) = hid else {
                                            ok_bank = false;
                                            break;
                                        };
                                        let (ent, sgn) = id_parts(id);
                                        if (seen_mask >> ent) & 1 != 0 {
                                            ok_bank = false;
                                            break;
                                        }
                                        seen_mask |= 1u128 << ent;
                                        entries[g] = ent;
                                        signs[g] = sgn;
                                    }
                                    if !ok_bank {
                                        continue;
                                    }
                                    let Some((tags, w_nums)) = eval_schedule(&entries) else {
                                        continue;
                                    };
                                    if !has_private(&entries, &tags, n_shared) {
                                        continue;
                                    }
                                    if !branch_is_canonical(&entries, branch_if, n_shared) {
                                        continue;
                                    }
                                    if arrangements_cap2(&entries, &tags) != 1 {
                                        continue;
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
                                                TagsV2Solution {
                                                    branch_if,
                                                    entries,
                                                    signs,
                                                    tags,
                                                    w_nums,
                                                },
                                            ));
                                        }
                                    }
                                    return true;
                                }
                                false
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
            return Ok(TagsV2Found {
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
    use crate::interp::{verify_input, Flags};
    use crate::spend::{Funding, SearchSeed, SpendTemplate};
    use bitcoin::consensus::encode::serialize as btc_serialize;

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

    fn verify_core26(tx: &Transaction, input_idx: usize, spk: &[u8], amount: u64) {
        verify_input(tx, input_idx, spk, amount, Flags::STANDARD)
            .expect("interp(STANDARD) must accept");
        let raw = btc_serialize(tx);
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
    fn opt_v2_script_size_ops_and_alignment() {
        let lock = TagsV2Lock::derive(&[0x11; 32], Network::Mainnet, 0).unwrap();
        let p = lock.public();
        assert_eq!(p.script.len(), 3_592, "opt-v2-57-58-d5d6 must be 3,592 B");
        assert_eq!(count_ops(&p.script).unwrap(), 201, "must be 201 ops");
        assert_eq!(p.shared_coms.len(), N_SHARED);
        assert_eq!(p.bank0_coms.len(), K_PRIVATE);
        assert_eq!(p.bank1_coms.len(), K_PRIVATE);

        // Verify both D_5 and D_8 align to pre_len % 64 == 52 (slot = 44, q = 11, r = 0).
        let funding = dummy_funding(p.script_pubkey(), 100_000, 1);
        let dest = TxOut {
            value: Amount::from_sat(90_000),
            script_pubkey: ScriptBuf::from_bytes(
                [0x00, 0x14].into_iter().chain([0x22; 20]).collect(),
            ),
        };
        let tpl = SpendTemplate::for_funding(crate::kind::Family::Pins, &funding, vec![dest])
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap();
        let tx = tpl.tx_with(&[0x33; 32], 0);
        let pre5 = crate::tx::bip143_preimage(
            &tx,
            0,
            &p.script[p.code_offsets[5]..],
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
        assert_eq!(pre5.len(), 244);
        assert_eq!(pre8.len(), 180);
        assert_eq!(pre5.len() % 64, 52);
        assert_eq!(pre8.len() % 64, 52);

        // Check spend vsize bound matches ~1,459 vB for 1 P2WPKH output.
        let p2wpkh: Vec<u8> = [0x00, 0x14].into_iter().chain([0x44; 20]).collect();
        let vsize = p.spend_vsize(&[&p2wpkh]);
        assert!(
            (1_450..=1_465).contains(&vsize),
            "expected ~1,459 vB, got {vsize}"
        );
    }

    #[test]
    fn schedule_round_trip_and_cross_bank_rejection() {
        // Test an all-shared draw: check_disclosure must reject it even if mu == 1!
        let all_shared = [1, 3, 7, 12, 19, 25, 33, 41];
        if let Some((tags, w_nums)) = eval_schedule(&all_shared) {
            assert_eq!(entries_of(&w_nums), Some((all_shared, tags)));
            if tags.iter().all(|&t| t < N_SHARED) {
                assert!(check_disclosure(&TagsV2Layout::opt_v2(), &all_shared, true).is_err());
                assert!(check_disclosure(&TagsV2Layout::opt_v2(), &all_shared, false).is_err());
            }
        }
        // Test pseudo-random draws across the full 0..114 pool: entries_of must invert eval_schedule,
        // and ~68% should pass mu == 1 with at least one private entry/tag.
        let mut st: u64 = 0x1234_5678_9abc_def0;
        let mut next = || {
            st = st.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = st;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        let mut pool: Vec<usize> = (0..N_POOL).collect();
        let mut found_valid = 0usize;
        let mut found_all_shared_rejected = 0usize;
        for _ in 0..100 {
            for i in 0..H_GATES {
                let j = i + usize::try_from(next() % (N_POOL - i) as u64).unwrap();
                pool.swap(i, j);
            }
            let entries: [usize; H_GATES] = pool[..H_GATES].try_into().unwrap();
            if let Some((tags, w_nums)) = eval_schedule(&entries) {
                assert_eq!(entries_of(&w_nums), Some((entries, tags)));
                if arrangements_cap2(&entries, &tags) == 1 && has_private(&entries, &tags, N_SHARED)
                {
                    assert!(check_disclosure(&TagsV2Layout::opt_v2(), &entries, true).is_ok());
                    let expect_else = entries.iter().any(|&e| e >= N_SHARED);
                    assert_eq!(
                        check_disclosure(&TagsV2Layout::opt_v2(), &entries, false).is_ok(),
                        expect_else
                    );
                    found_valid += 1;
                }
            }
        }
        // Explicit all-shared draw check
        let mut shared_pool: Vec<usize> = (0..N_SHARED).collect();
        for _ in 0..200 {
            for i in 0..H_GATES {
                let j = i + usize::try_from(next() % (N_SHARED - i) as u64).unwrap();
                shared_pool.swap(i, j);
            }
            let entries: [usize; H_GATES] = shared_pool[..H_GATES].try_into().unwrap();
            if let Some((tags, w_nums)) = eval_schedule(&entries) {
                assert_eq!(entries_of(&w_nums), Some((entries, tags)));
                if tags.iter().all(|&t| t < N_SHARED) {
                    assert!(check_disclosure(&TagsV2Layout::opt_v2(), &entries, true).is_err());
                    assert!(check_disclosure(&TagsV2Layout::opt_v2(), &entries, false).is_err());
                    found_all_shared_rejected += 1;
                } else if arrangements_cap2(&entries, &tags) == 1 {
                    assert!(check_disclosure(&TagsV2Layout::opt_v2(), &entries, true).is_ok());
                    assert!(check_disclosure(&TagsV2Layout::opt_v2(), &entries, false).is_err());
                }
            }
        }
        assert!(
            found_valid >= 40,
            "expected ~68% mu=1, got {found_valid}/100"
        );
        assert!(
            found_all_shared_rejected >= 1,
            "expected all-shared rejection"
        );
    }

    #[test]
    fn tags_v2_if_else_and_negative_tampers() {
        let key = VaultKey([0x77; 32]);
        let lock = TagsV2Lock::from_key(&key, crate::kind::test_lengths::tags_v2()).unwrap();
        let spk = lock.public().script_pubkey();
        let funding = dummy_funding(spk.clone(), 500_000, 9);
        let dest = TxOut {
            value: Amount::from_sat(490_000),
            script_pubkey: ScriptBuf::from_bytes(
                [0x00, 0x14].into_iter().chain([0x55; 20]).collect(),
            ),
        };
        let tpl = SpendTemplate::for_funding(crate::kind::Family::Pins, &funding, vec![dest])
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap()
            .with_width(crate::spend::EpochWidth::for_kind(
                crate::kind::LockKind::Tags80V2,
            ));
        assert_eq!(tpl.width(), crate::spend::EpochWidth::Bits24);
        let base_tx = tpl.tx_with(&[0u8; 32], 0);
        let seed = SearchSeed::saved([0x42; 32]);
        let ctrl = crate::search::Control::new();

        // Also verify search::tags_v2 (Engine + Mode-5 GPU table + Mode-1 Fresh) end-to-end!
        let job5 = crate::job::tags_v2_epoch_job(&lock, &tpl, &seed, 0).unwrap();
        let tab5 = crate::gpu::table(&job5).unwrap();
        assert!(!tab5.is_empty());
        let opts = crate::search::Options {
            threads: 2,
            nonce_batch: 1 << 14,
            subset_batch: 1 << 10,
            max_nonces: 1 << 22,
        };
        let crate::search::Outcome::Found(eng_found) =
            crate::search::tags_v2(&lock, &tpl, &seed, None, &ctrl, &opts).unwrap()
        else {
            panic!("expected search::tags_v2 to find a solution");
        };
        let eng_signed = lock
            .assemble_as(&eng_found.tx, &funding, &eng_found.sol, SpendMode::TwoLevel)
            .unwrap();
        verify_core26(&eng_signed, 0, &spk, funding.amount());

        // 1. IF branch (Bank 0)
        let found_if = grind(
            &lock,
            &base_tx,
            0,
            funding.amount(),
            seed.expose(),
            GrindSlot::Mode5LockTime,
            Some(true),
            &ctrl,
            4,
        )
        .unwrap();
        assert!(found_if.sol.branch_if);
        assert_eq!(found_if.tx, tpl.tx_at(&seed, found_if.k));
        let signed_if = lock
            .assemble_as(&found_if.tx, &funding, &found_if.sol, SpendMode::TwoLevel)
            .unwrap();
        verify_core26(&signed_if, 0, &spk, funding.amount());

        // Verify disclosure picks check matches!
        let picks: Vec<(usize, i8)> = found_if
            .sol
            .entries
            .iter()
            .copied()
            .zip(found_if.sol.signs)
            .collect();
        assert!(crate::gate::tags_v2_discloses_picks(
            &lock.public().layout,
            &signed_if,
            funding.amount(),
            &picks,
            found_if.sol.branch_if,
        ));
        assert!(!crate::gate::tags_v2_discloses_picks(
            &lock.public().layout,
            &signed_if,
            funding.amount(),
            &picks,
            !found_if.sol.branch_if,
        ));

        // 2. ELSE branch (Bank 1)
        let found_else = grind(
            &lock,
            &base_tx,
            0,
            funding.amount(),
            seed.expose(),
            GrindSlot::Mode5LockTime,
            Some(false),
            &ctrl,
            4,
        )
        .unwrap();
        assert!(!found_else.sol.branch_if);
        assert_eq!(found_else.tx, tpl.tx_at(&seed, found_else.k));
        assert!(branch_is_canonical(
            &found_else.sol.entries,
            false,
            N_SHARED
        ));
        let signed_else = lock
            .assemble_as(
                &found_else.tx,
                &funding,
                &found_else.sol,
                SpendMode::TwoLevel,
            )
            .unwrap();
        verify_core26(&signed_else, 0, &spk, funding.amount());

        // 3. Negative tamper tests on signed_if:
        let orig_wit: Vec<Vec<u8>> = signed_if.input[0]
            .witness
            .iter()
            .map(<[u8]>::to_vec)
            .collect();
        assert_eq!(orig_wit.len(), 49);

        // 3a. Wrong |T_5| (OP_SIZE OP_PICK tamper: append a byte or replace with shorter sig)
        {
            let mut bad = signed_if.clone();
            let mut w = orig_wit.clone();
            w[17].pop(); // W[17] is T_5
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err());
        }
        // 3b. Flipped bit in tag_0 (W[33])
        {
            let mut bad = signed_if.clone();
            let mut w = orig_wit.clone();
            w[33][0] ^= 0x01;
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err());
        }
        // 3c. Swapped pubkeys B_0 (W[24]) <-> B_1 (W[23])
        {
            let mut bad = signed_if.clone();
            let mut w = orig_wit.clone();
            w.swap(23, 24);
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err());
        }
        // 3d. Non-minimal MINIMALIF branch selector (W[46] = [0x02])
        {
            let mut bad = signed_if.clone();
            let mut w = orig_wit.clone();
            w[46] = vec![0x02];
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err());
        }
        // 3e. Forged m = 11 at W[19] (CLEANSTACK)
        {
            let mut bad = signed_if.clone();
            let mut w = orig_wit;
            w[19] = encode_num(11);
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err());
        }
    }

    #[test]
    fn tags_v2_0x81_multi_input_consolidation() {
        let mut layout = crate::kind::test_lengths::tags_v2();
        layout.sighash_type = SIGHASH_ALL_ANYONECANPAY;
        let lock0 = TagsV2Lock::from_key(&VaultKey([0x81; 32]), layout.clone()).unwrap();
        let lock1 = TagsV2Lock::from_key(&VaultKey([0x82; 32]), layout).unwrap();
        let f0 = dummy_funding(lock0.public().script_pubkey(), 200_000, 10);
        let f1 = dummy_funding(lock1.public().script_pubkey(), 300_000, 11);

        // Zero OP_RETURN! Both inputs consolidated into 1 P2WPKH output.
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
        // Grind each input independently via 0x81 nSequence!
        let found0 = grind(
            &lock0,
            &tx,
            0,
            f0.amount(),
            &[0xa1; 32],
            GrindSlot::AnyoneCanPaySequence,
            None,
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
            None,
            &ctrl,
            4,
        )
        .unwrap();
        tx.input[1].sequence = found1.tx.input[1].sequence;

        // Assemble both witnesses on the finalized 2-input tx (owner_sig signs SIGHASH_ALL after both sequences are set!)
        tx.input[0].witness = lock0
            .assemble_witness(&tx, 0, f0.amount(), &found0.sol)
            .unwrap();
        tx.input[1].witness = lock1
            .assemble_witness(&tx, 1, f1.amount(), &found1.sol)
            .unwrap();

        verify_core26(&tx, 0, &lock0.public().script_pubkey(), f0.amount());
        verify_core26(&tx, 1, &lock1.public().script_pubkey(), f1.amount());
    }

    #[test]
    fn tags_v2_grind_respects_branch_is_canonical_for_forced_bank1() {
        let key = VaultKey([0x77; 32]);
        let lock = TagsV2Lock::from_key(&key, crate::kind::test_lengths::tags_v2()).unwrap();
        let spk = lock.public().script_pubkey();
        let funding = dummy_funding(spk.clone(), 500_000, 12);
        let dest = TxOut {
            value: Amount::from_sat(490_000),
            script_pubkey: ScriptBuf::from_bytes(
                [0x00, 0x14].into_iter().chain([0x66; 20]).collect(),
            ),
        };
        let tpl = SpendTemplate::for_funding(crate::kind::Family::Pins, &funding, vec![dest])
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap()
            .with_width(crate::spend::EpochWidth::for_kind(
                crate::kind::LockKind::Tags80V2,
            ));
        let base_tx = tpl.tx_with(&[0u8; 32], 0);
        let ctrl = crate::search::Control::new();

        // Find a seed whose lowest Bank 0 hit has all 8 gate entries in the shared prefix (< N_SHARED)
        // with a private tag: without `branch_is_canonical`, `grind(..., force_branch = Some(false))`
        // would return that exact `k` under Bank 1, which `check_disclosure` / `assemble_witness` rejects.
        let mut target_seed = None;
        for s in 0u16..2000 {
            let mut seed_bytes = [0u8; 32];
            seed_bytes[..2].copy_from_slice(&s.to_le_bytes());
            let found_if = grind(
                &lock,
                &base_tx,
                0,
                funding.amount(),
                &seed_bytes,
                GrindSlot::Mode5LockTime,
                Some(true),
                &ctrl,
                2,
            )
            .unwrap();
            if found_if.sol.entries.iter().all(|&e| e < N_SHARED) {
                target_seed = Some((seed_bytes, found_if.k));
                break;
            }
        }
        let (seed_bytes, non_canonical_k) =
            target_seed.expect("expected a seed with an all-shared-entries Bank 0 hit");

        let found_else = grind(
            &lock,
            &base_tx,
            0,
            funding.amount(),
            &seed_bytes,
            GrindSlot::Mode5LockTime,
            Some(false),
            &ctrl,
            2,
        )
        .unwrap();
        assert!(!found_else.sol.branch_if);
        assert_ne!(
            found_else.k, non_canonical_k,
            "grind(force_branch=Some(false)) must skip the all-shared-entries non-canonical hit"
        );
        assert!(branch_is_canonical(
            &found_else.sol.entries,
            false,
            N_SHARED
        ));
        let signed = lock
            .assemble_as(
                &found_else.tx,
                &funding,
                &found_else.sol,
                SpendMode::TwoLevel,
            )
            .unwrap();
        verify_core26(&signed, 0, &spk, funding.amount());
    }

    /// Regression test for the margin-0 deferred-tag pool-boundary swap:
    /// When `tc = |w5 - w6| = 107 = (top - 1) + pool` at `check_tag(1)`, a margin-0 stack
    /// let an attacker set `W_tag1 = RIPEMD160(pool[last])` (zero secret knowledge) and pass
    /// the tag check. With `Tag(3..0)` placed 4 slots deeper (below `A_5, A_6, T_7, A_7`),
    /// `tc = 107` rolls `A_7` instead of `Tag(1)` and `verify_input` must reject the spend.
    #[test]
    fn tags_v2_rejects_deferred_tag_pool_boundary_swap() {
        let key = VaultKey([0x77; 32]);
        let lock = TagsV2Lock::from_key(&key, crate::kind::test_lengths::tags_v2()).unwrap();
        let spk = lock.public().script_pubkey();
        let funding = dummy_funding(spk.clone(), 500_000, 13);
        let dest = TxOut {
            value: Amount::from_sat(490_000),
            script_pubkey: ScriptBuf::from_bytes(
                [0x00, 0x14].into_iter().chain([0x67; 20]).collect(),
            ),
        };
        let tpl = SpendTemplate::for_funding(crate::kind::Family::Pins, &funding, vec![dest])
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap()
            .with_width(crate::spend::EpochWidth::for_kind(
                crate::kind::LockKind::Tags80V2,
            ));
        let seed = SearchSeed::saved([0x55; 32]);

        // Scan for a real 8-gate Bank 0 match where `tc = |w5 - w6| == 107` and `ta`/`tb` are
        // valid in-pool deferred tags (only `tag_1` is out of pool bounds at `tc - 2 = 105`).
        let bank = lock.bank_scalars(true);
        let tbl = Zeroizing::new(signed_table(&bank));
        let mut bounds_arr = [(U256::ZERO, U256::ZERO); H_GATES];
        for (i, slot) in bounds_arr.iter_mut().enumerate() {
            *slot = bounds(lock.public.layout.d[i]).unwrap();
        }
        let mut forged: Option<Transaction> = None;
        for k in 0u64..200_000 {
            let tx = tpl.tx_at(&seed, k);
            let digs = lock.digests(&tx, 0, funding.amount()).unwrap();
            let z_hub = &digs[H_GATES];
            let mut entries = [0usize; H_GATES];
            let mut signs = [0i8; H_GATES];
            let mut used_mask = 0u128;
            let mut ok = true;
            for g in 0..H_GATES {
                let gap = predicate::distance(z_hub, &digs[g]);
                let Some(id) = lookup(&tbl, &gap, &bounds_arr[g].0, &bounds_arr[g].1) else {
                    ok = false;
                    break;
                };
                let (ent, sgn) = id_parts(id);
                if (used_mask >> ent) & 1 != 0 {
                    ok = false;
                    break;
                }
                used_mask |= 1u128 << ent;
                entries[g] = ent;
                signs[g] = sgn;
            }
            if !ok {
                continue;
            }
            // Simulate pool up to check_tag(1) to find tc == 107 with valid tag_0, tag_2, tag_3.
            let mut pool: Vec<usize> = (0..N_POOL).collect();
            let take = |pool: &mut Vec<usize>, elem: usize| -> Option<usize> {
                let r = pool.iter().position(|&x| x == elem)?;
                pool.remove(r);
                Some(r)
            };
            let Some(r1) = take(&mut pool, entries[1]) else {
                continue;
            };
            let w1 = r1 + 3;
            let Some(r0) = take(&mut pool, entries[0]) else {
                continue;
            };
            let w0 = r0 + 2;
            let ta = w0.abs_diff(w1);
            let Some(r4) = take(&mut pool, entries[4]) else {
                continue;
            };
            let w4 = r4 + 6;
            let Some(r3) = take(&mut pool, entries[3]) else {
                continue;
            };
            let w3 = r3 + 5;
            let Some(r2) = take(&mut pool, entries[2]) else {
                continue;
            };
            let w2 = r2 + 4;
            if w4 < 3 || w4 - 3 >= pool.len() {
                continue;
            }
            let tag0 = pool.remove(w4 - 3);
            let tb = w2.abs_diff(w3);
            let Some(r6) = take(&mut pool, entries[6]) else {
                continue;
            };
            let w6 = r6 + 5;
            let Some(r5) = take(&mut pool, entries[5]) else {
                continue;
            };
            let w5 = r5 + 4;
            let tc = w5.abs_diff(w6);
            if tc != 107 {
                continue;
            }
            let Some(r7) = take(&mut pool, entries[7]) else {
                continue;
            };
            let w7 = r7 + 3;
            assert_eq!(pool.len(), 105);
            // At margin 0, tc = 107 would consume pool[104] (the last pool commitment) as tag_1.
            let pool_last_idx = pool.pop().unwrap();
            if tb < 1 || tb > pool.len() {
                continue;
            }
            let tag2 = pool.remove(tb - 1);
            if ta >= pool.len() {
                continue;
            }
            let tag3 = pool.remove(ta);

            // Build complete valid witness except tag_1 = RIPEMD160(pool[last]) (public commitment!).
            let sh = lock.public.layout.sighash_type;
            let mut sigmas = Vec::with_capacity(H_GATES);
            let mut ts = Vec::with_capacity(H_GATES);
            let mut a_keys = Vec::with_capacity(H_GATES);
            let mut b_keys = Vec::with_capacity(H_GATES);
            for (i, &z_gate) in digs.iter().take(H_GATES).enumerate() {
                let s = &bank[entries[i]];
                let mut sigma = Zeroizing::new([0u8; ec::DER_MAX]);
                let n = ec::der_into(&R, s, sh, &mut sigma);
                let (t_sig, a_pk, b_pk) = predicate_items_sighash(z_hub, &z_gate, s, signs[i], sh)
                    .unwrap()
                    .unwrap();
                sigmas.push(sigma[..n].to_vec());
                ts.push(t_sig);
                a_keys.push(a_pk);
                b_keys.push(b_pk);
            }
            let make_tag = |idx: usize| -> Vec<u8> {
                let mut sigma_t = Zeroizing::new([0u8; ec::DER_MAX]);
                let n = ec::der_into(&R, &bank[idx], sh, &mut sigma_t);
                sha256_bytes(&sigma_t[..n]).to_vec()
            };
            let pool_last_com = if pool_last_idx < N_SHARED {
                lock.public.shared_coms[pool_last_idx]
            } else {
                lock.public.bank0_coms[pool_last_idx - N_SHARED]
            };
            let forged_tag1 = ripemd160::Hash::hash(&pool_last_com)
                .to_byte_array()
                .to_vec();
            let owner_z = bip143_digest(
                &tx,
                0,
                &lock.public.script,
                funding.amount(),
                u32::from(SIGHASH_ALL),
            )
            .unwrap();
            let owner_u = Zeroizing::new(U256::from_be_bytes(&lock.owner_sk).reduce());
            let owner_sig = ec::sign(&owner_u, &owner_z).unwrap();

            let w_nums = [w0, w1, w2, w3, w4, w5, w6, w7];
            let mut w = Witness::new();
            w.push(&sigmas[7]);
            w.push(b_keys[7]);
            w.push(&sigmas[6]);
            w.push(b_keys[6]);
            w.push(&sigmas[5]);
            w.push(b_keys[5]);
            w.push([]);
            for i in (0..5).rev() {
                w.push(&sigmas[i]);
            }
            for t in &ts[..7] {
                w.push(t);
            }
            w.push(encode_num(12));
            for i in (0..5).rev() {
                w.push(b_keys[i]);
            }
            for a in &a_keys[..5] {
                w.push(a);
            }
            // W[30..33]: tag_3, tag_2, forged tag_1 (RIPEMD160(pool[last])), tag_0
            w.push(make_tag(tag3));
            w.push(make_tag(tag2));
            w.push(forged_tag1);
            w.push(make_tag(tag0));
            for a in &a_keys[5..7] {
                w.push(a);
            }
            w.push(&ts[7]);
            w.push(a_keys[7]);
            for i in (0..H_GATES).rev() {
                w.push(encode_num(i64::try_from(w_nums[i]).unwrap()));
            }
            w.push([0x01]);
            w.push(&owner_sig);
            w.push(&lock.public.script);

            let mut tx_forged = tx;
            tx_forged.input[0].witness = w;
            forged = Some(tx_forged);
            break;
        }
        let tx_forged = forged.expect("expected to construct a tc == 107 boundary-swap tx");
        assert!(
            verify_input(&tx_forged, 0, &spk, funding.amount(), Flags::STANDARD).is_err(),
            "margin-4 tag stack must reject tc = 107 pool-boundary swap"
        );
        let raw = btc_serialize(&tx_forged);
        assert!(
            bitcoinconsensus::verify_with_flags(
                &spk,
                funding.amount(),
                &raw,
                None,
                0,
                bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
            )
            .is_err(),
            "bitcoinconsensus must reject tc = 107 pool-boundary swap"
        );
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn tags_v2_rejects_0x81_mode5_nonzero_locktime_and_bits28_two_level() {
        let mut layout81 = crate::kind::test_lengths::tags_v2();
        layout81.sighash_type = SIGHASH_ALL_ANYONECANPAY;
        let lock81 = TagsV2Lock::from_key(&VaultKey([0x91; 32]), layout81).unwrap();
        let funding = dummy_funding(lock81.public().script_pubkey(), 500_000, 91);
        let dest = TxOut {
            value: Amount::from_sat(495_000),
            script_pubkey: ScriptBuf::from_bytes(
                [0x00, 0x14].into_iter().chain([0x44; 20]).collect(),
            ),
        };
        let tpl = SpendTemplate::for_kind(
            crate::kind::LockKind::Tags80V2,
            &funding,
            vec![dest.clone()],
        )
        .unwrap();
        assert_eq!(tpl.width(), crate::spend::EpochWidth::Bits24);
        let base_tx = tpl.tx_with(&[0u8; 32], 0);
        let ctrl = crate::search::Control::new();

        // 0x81 layout MUST reject Mode5LockTime
        assert!(grind(
            &lock81,
            &base_tx,
            0,
            funding.amount(),
            &[0x12; 32],
            GrindSlot::Mode5LockTime,
            None,
            &ctrl,
            2,
        )
        .is_err());

        // Mode5LockTime MUST reject a transaction without a trailing 0-sat 34-byte OP_RETURN salt
        let prod_test_lock =
            TagsV2Lock::from_key(&VaultKey([0x93; 32]), crate::kind::test_lengths::tags_v2())
                .unwrap();
        let mut no_salt_tx = base_tx.clone();
        no_salt_tx.output.pop();
        assert!(grind(
            &prod_test_lock,
            &no_salt_tx,
            0,
            funding.amount(),
            &[0x12; 32],
            GrindSlot::Mode5LockTime,
            None,
            &ctrl,
            2,
        )
        .is_err());

        // AnyoneCanPaySequence MUST reject non-zero base_tx.lock_time
        let mut locked_tx = base_tx;
        locked_tx.lock_time = LockTime::from_consensus(500_000_001);
        assert!(grind(
            &lock81,
            &locked_tx,
            0,
            funding.amount(),
            &[0x12; 32],
            GrindSlot::AnyoneCanPaySequence,
            None,
            &ctrl,
            2,
        )
        .is_err());

        // Production tags-80-v2 TwoLevel search MUST reject EpochWidth::Bits28 (preventing 3.24 b loss)
        let prod_lock =
            TagsV2Lock::from_key(&VaultKey([0x92; 32]), TagsV2Layout::opt_v2()).unwrap();
        let prod_funding = dummy_funding(prod_lock.public().script_pubkey(), 500_000, 92);
        let bad_tpl =
            SpendTemplate::for_funding(crate::kind::Family::Pins, &prod_funding, vec![dest])
                .unwrap()
                .with_mode(SpendMode::TwoLevel)
                .unwrap();
        assert_eq!(bad_tpl.width(), crate::spend::EpochWidth::Bits28);
        let opts = crate::search::Options {
            threads: 1,
            nonce_batch: 64,
            subset_batch: 64,
            max_nonces: 64,
        };
        assert!(crate::search::tags_v2(
            &prod_lock,
            &bad_tpl,
            &SearchSeed::saved([0x33; 32]),
            None,
            &ctrl,
            &opts,
        )
        .is_err());
    }
}
