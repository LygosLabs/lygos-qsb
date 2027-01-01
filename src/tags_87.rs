//! Standard+ Lock (`tags-87`, `opt-87-1b-n84-d6d0`): post-quantum single-sig P2WSH with
//! Lean-certified `2^-82.183` unconditional all-18-key peeling (`2^-86.994` matched-key) forgery
//! bound (`2,103 B <= 3,600 B`, `201 / 201` consensus ops, `54` witness items, `1,142 vB` spend).
//!
//! Combines:
//! - Single-bank commitment pool (`N = 84` `PUSH(20)`s, zero `OP_IF`/`OP_ELSE`/`OP_ENDIF` branching,
//!   `-317 vB` smaller on-chain than `tags-80-v2`),
//! - Asymmetric deferred post-tag `g = 5` schedule `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]`
//!   (`67.53%` valid, `43.34%` exact `mu = 1` acceptance -> `~2.77 B` expected tries, `~34.6 s` on
//!   iPhone 15/16 Pro with TV7 at `80 M/s`),
//! - Star-topology `(D_i, D_9)` gates (`H = 9`) with `OP_SIZE OP_PICK` and Hub `D_9` using
//!   `OP_15 OP_CHECKMULTISIGVERIFY` + `3x OP_CHECKSIGVERIFY`, with zero `[64..=73]` DER dead-zone
//!   hits across all 9 gates (`max_pk_depth <= 63`, Consensus 256-hashtype + high-S cross-pubkey
//!   bit loss `< 1.2e-11` bits),
//! - Window profile `[58, 59, 59, 59, 59, 59, 57, 59, 59]` + `PUSH(17)` (`18 B`) tail so both
//!   `D_6` (`244 B`) and Hub `D_9` (`180 B`) align to `pre_len % 64 = 52` (`q = 11`, `r = 0`,
//!   4-compression floor on both `0x01` Mode-5 `nLockTime` and `0x81` `nSequence` consolidation).

#![allow(
    clippy::indexing_slicing,
    reason = "fixed-size gate arrays (H_GATES = 9, G_TAGS = 5) and checked pool/slice bounds"
)]

use bitcoin::hashes::{ripemd160, sha256, Hash};
use bitcoin::transaction::Version;
use bitcoin::{
    absolute::LockTime, Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Witness,
};
use zeroize::Zeroizing;

use crate::derive::{self, VaultKey};
use crate::kind::LockKind;
use crate::pins::{
    MAX_STANDARD_P2WSH_ITEM, MAX_STANDARD_P2WSH_ITEMS, MAX_STANDARD_P2WSH_SCRIPT, OPENING_MAX,
};
use crate::predicate::{self, bounds, check_windows, id_parts, lookup, signed_table, R};
use crate::script::{
    count_ops, encode_num, num, push, separators_after, MAX_OPS, OP_1, OP_15, OP_2DROP, OP_2DUP,
    OP_3DUP, OP_ABS, OP_CHECKMULTISIGVERIFY, OP_CHECKSIGVERIFY, OP_CODESEPARATOR, OP_EQUALVERIFY,
    OP_HASH160, OP_PICK, OP_RIPEMD160, OP_ROLL, OP_SIZE, OP_SUB,
};
use crate::spend::{Funding, SpendMode};
use crate::tags_v2::{predicate_items_sighash, SIGHASH_ALL_ANYONECANPAY};
use crate::tx::{bip143_digest, p2wsh_script_pubkey, SIGHASH_ALL};
use crate::u256::{N as SECP_N, U256};
use crate::{ec, Network, QsbError};

pub use crate::kind::Tags87Layout;

/// Single-bank commitment pool size (`N = 84`).
pub const N_POOL: usize = 84;
/// Star-topology gates (`D_0 .. D_8` paired against Hub `D_9`).
pub const H_GATES: usize = 9;
/// Post-tag count (`g = 5`: 2 immediate + 3 deferred).
pub const G_TAGS: usize = 5;
/// Trailing truthy push size (`PUSH(17)` = `1 + 17 = 18 B`) aligning both `D_6` and `D_9` to `mod 64 = 52`.
pub const PAD_BYTES: usize = 18;
/// Production window limits `[d_0 .. d_8]` (`2^-82.183` all-18-key / `2^-86.994` matched, zero `[64..=73]` dead-zone hits).
pub const LIMITS: [u8; H_GATES] = [58, 59, 59, 59, 59, 59, 57, 59, 59];
/// Tightest gate (`d = 57` at `D_6`, `244 B`, `mod 64 = 52`).
pub const TIGHT_GATE: usize = 6;
/// Secondary tight gate (`d = 58` at `D_0`).
pub const SECOND_GATE: usize = 0;
/// Witness items excluding `witnessScript` (`W[0..52]`, plus `W[53] = witnessScript` = 54 total).
pub const WITNESS_STACK_ITEMS: usize = 53;

/// Exact witness indices `(Sigma_i, T_i, A_i, B_i)` for gates `0..9` in the 53-item stack `W[0..52]`.
pub(crate) const WITNESS_POSITIONS: [(usize, usize, usize, usize); H_GATES] = [
    (12, 13, 29, 28), // gate 0
    (11, 14, 30, 27), // gate 1
    (10, 15, 31, 26), // gate 2
    (9, 16, 32, 25),  // gate 3
    (8, 17, 38, 24),  // gate 4
    (7, 18, 39, 23),  // gate 5
    (4, 19, 40, 5),   // gate 6
    (2, 20, 41, 3),   // gate 7
    (0, 21, 42, 1),   // gate 8
];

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

/// Deterministic cell-based scalar derivation for single-bank `N = 84`: partitions `(L_59, n/2 - L_59]`
/// into `84` equal cells of width `W > 2*L_59`, Fisher-Yates shuffles the cells, and draws one
/// jittered scalar per cell so all `2*N` signed scalars remain strictly more than `2*L_59` apart.
fn derive_scalars(seed: &[u8; 32]) -> Result<Zeroizing<Vec<U256>>, QsbError> {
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

    let mut cells = Zeroizing::new(core::array::from_fn::<usize, N_POOL, _>(|i| i));
    for i in (1..N_POOL).rev() {
        let mut msg = Zeroizing::new([0u8; 40]);
        msg[..32].copy_from_slice(seed);
        msg[32..].copy_from_slice(&(i as u64).to_le_bytes());
        let h = Zeroizing::new(sha256_bytes(&*msg));
        let mut r_bytes = Zeroizing::new([0u8; 8]);
        r_bytes.copy_from_slice(&h[..8]);
        let r = usize::try_from(u64::from_le_bytes(*r_bytes) % (i as u64 + 1)).unwrap_or(0);
        cells.swap(i, r);
    }

    let sb = spread.bits();
    let shift = 256u32.saturating_sub(sb.saturating_sub(1));
    let mut scalars = Zeroizing::new(Vec::with_capacity(N_POOL));
    for (i, &cell) in cells.iter().enumerate() {
        let mut msg = Zeroizing::new([0u8; 32 + 14 + 8]);
        msg[..32].copy_from_slice(seed);
        msg[32..46].copy_from_slice(b"tags-87/scalar");
        msg[46..].copy_from_slice(&(i as u64).to_le_bytes());
        let h = Zeroizing::new(sha256_bytes(&*msg));
        let raw_off = Zeroizing::new(U256::from_be_bytes(&h));
        let off = Zeroizing::new(raw_off.shr(shift));
        scalars.push(
            lo.overflowing_add(&mul_small(&width, cell as u64))
                .0
                .overflowing_add(&off)
                .0,
        );
    }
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

/// Build the Standard+ Lock (`tags-87`) witnessScript from public commitments, owner pubkey, and
/// deterministic tail pad seed. Audits the `[64..=73]` DER dead zone at all 9 gates, script size
/// `<= 3,600 B`, and consensus op count `<= 201`.
#[allow(
    clippy::too_many_lines,
    reason = "sequential Bitcoin Script emission with symbolic stack tracking"
)]
pub fn build_script(
    layout: &Tags87Layout,
    owner_pk: &[u8; 33],
    coms: &[[u8; 20]],
    pad_seed: &[u8; 32],
) -> Result<Vec<u8>, QsbError> {
    if coms.len() != N_POOL {
        return Err(QsbError::Setup(format!(
            "tags-87 commitment pool size {} != {N_POOL}",
            coms.len()
        )));
    }

    // Witness stack below the pool (W[0..51]): 52 items.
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

    let mut s = Vec::with_capacity(2_200);
    // 1. Owner ECDSA signature check (SIGHASH_ALL)
    s.extend(push(owner_pk));
    s.push(OP_CHECKSIGVERIFY);

    // 2. Single-bank commitment pool of N = 84 commitments (pushed C_83 down to C_0)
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
            .ok_or_else(|| QsbError::Setup(format!("tags-87 missing stack label {lab:?}")))?;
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
        return Err(QsbError::Setup("tags-87 schedule stack imbalance".into()));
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

    // 5. Star Hub D_9 checks: OP_15 CHECKMULTISIGVERIFY (15 pairs), 3x CHECKSIGVERIFY
    s.extend([
        OP_15,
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

/// Public data of a Standard+ Lock (`tags-87`) vault.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tags87Public {
    pub layout: Tags87Layout,
    pub coms: Vec<[u8; 20]>,
    pub pubkey: [u8; 33],
    pub pad_seed: [u8; 32],
    pub script: Vec<u8>,
    /// Byte offsets right after each `OP_CODESEPARATOR` (`0` followed by 9 separator offsets = 10 digests `D_0..D_9`).
    pub code_offsets: [usize; H_GATES + 1],
}

impl Tags87Public {
    /// Build from public commitments and owner pubkey (used for keyless vsize bounds and verification).
    pub fn for_layout(
        layout: Tags87Layout,
        coms: Vec<[u8; 20]>,
        pubkey: [u8; 33],
        pad_seed: &[u8; 32],
    ) -> Result<Self, QsbError> {
        if !matches!(layout.sighash_type, SIGHASH_ALL | SIGHASH_ALL_ANYONECANPAY) {
            return Err(QsbError::Setup(format!(
                "tags-87 unsupported sighash_type=0x{:02x} (expected 0x01 or 0x81)",
                layout.sighash_type
            )));
        }
        let mut seen_coms = std::collections::HashSet::with_capacity(coms.len());
        for c in &coms {
            if !seen_coms.insert(*c) {
                return Err(QsbError::Setup(
                    "tags-87 duplicate commitment in pool".into(),
                ));
            }
        }
        let script = build_script(&layout, &pubkey, &coms, pad_seed)?;
        let seps = separators_after(&script)?;
        if seps.len() != H_GATES {
            return Err(QsbError::Setup(format!(
                "tags-87 expected {H_GATES} separators, got {}",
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
        // W[33..37]: 5x tag (32 B)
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
        // W[53]: witnessScript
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

/// A Standard+ Lock (`tags-87`) vault with its secrets (zeroized on drop).
pub struct Tags87Lock {
    public: Tags87Public,
    owner_sk: Zeroizing<[u8; 32]>,
    scalars: Zeroizing<Vec<U256>>,
}

impl std::fmt::Debug for Tags87Lock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Tags87Lock")
            .field("public", &self.public)
            .finish_non_exhaustive()
    }
}

/// A verified Standard+ Lock (`tags-87`) spend solution (9 openings, 9 signs, 5 tags, 9 witness numbers).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tags87Solution {
    pub entries: [usize; H_GATES],
    pub signs: [i8; H_GATES],
    pub tags: [usize; G_TAGS],
    pub w_nums: [usize; H_GATES],
}

impl Tags87Lock {
    /// Derive production `tags-87` (`opt-87-1b-n84-d6d0`) vault `index` from SLIP-21 key.
    pub fn derive(slip21: &[u8; 32], network: Network, index: u32) -> Result<Self, QsbError> {
        let key = derive::vault_key(slip21, network, LockKind::Tags87, index)?;
        Self::from_key(&key, Tags87Layout::prod())
    }

    /// Derive a `Tags87Lock` from a per-vault `VaultKey` and `layout`.
    pub fn from_key(key: &VaultKey, layout: Tags87Layout) -> Result<Self, QsbError> {
        if !matches!(layout.sighash_type, SIGHASH_ALL | SIGHASH_ALL_ANYONECANPAY) {
            return Err(QsbError::Setup(format!(
                "tags-87 unsupported sighash_type=0x{:02x} (expected 0x01 or 0x81)",
                layout.sighash_type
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

        let scalars = derive_scalars(&key.0)?;
        check_windows(&scalars, 59)?;

        let coms: Vec<[u8; 20]> = scalars
            .iter()
            .map(|s| {
                let mut sig = Zeroizing::new([0u8; ec::DER_MAX]);
                let n = ec::der_into(&R, s, layout.sighash_type, &mut sig);
                hash160(sig.get(..n).unwrap_or_default())
            })
            .collect();

        let public = Tags87Public::for_layout(layout, coms, owner_pubkey, &pad_seed)?;
        Ok(Self {
            public,
            owner_sk: owner_secret,
            scalars,
        })
    }

    /// Public script, commitments, and layout.
    pub fn public(&self) -> &Tags87Public {
        &self.public
    }

    /// Borrow the 84 secret scalars directly (zero copy).
    pub fn scalars(&self) -> &[U256] {
        &self.scalars
    }

    /// The P2WSH output a funding may pay, checked independently of `build_script` by rebuilding the
    /// script via [`crate::proven::tags_87_script`] and verifying byte-for-byte equality with `self.public.script`.
    pub fn proven_script_pubkey(&self) -> Result<[u8; 34], QsbError> {
        let rebuilt = crate::proven::tags_87_script(
            &self.public.coms,
            &self.public.pubkey,
            &self.public.layout.d,
            self.public.layout.pad_bytes,
            &self.public.pad_seed,
        )?;
        if rebuilt != self.public.script {
            return Err(QsbError::Setup(
                "tags-87 witness script does not match its proven script".into(),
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

    /// Check whether `tx` + `input_idx` + `amount` satisfies all 9 gates, the `g = 5` schedule,
    /// and exact `mu == 1`, returning the solution if found.
    pub fn match_tx(
        &self,
        tx: &Transaction,
        input_idx: usize,
        amount: u64,
    ) -> Result<Option<Tags87Solution>, QsbError> {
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
        for g in 0..H_GATES {
            let dist = predicate::distance(z_hub, &digs[g]);
            let Some(id) = lookup(&tbl, &dist, &bounds_arr[g].0, &bounds_arr[g].1) else {
                return Ok(None);
            };
            let (ent, sgn) = id_parts(id);
            if (seen >> ent) & 1 != 0 {
                return Ok(None);
            }
            seen |= 1u128 << ent;
            entries[g] = ent;
            signs[g] = sgn;
        }
        let Some((tags, w_nums)) = eval_schedule(&entries) else {
            return Ok(None);
        };
        if arrangements_cap2(&entries, &tags) != 1 {
            return Ok(None);
        }
        Ok(Some(Tags87Solution {
            entries,
            signs,
            tags,
            w_nums,
        }))
    }

    /// Assemble the 54-item P2WSH witness for `tx` input `input_idx` (works for both `0x01` single-input
    /// and `0x81` multi-input consolidation).
    pub fn assemble_witness(
        &self,
        tx: &Transaction,
        input_idx: usize,
        amount: u64,
        sol: &Tags87Solution,
    ) -> Result<Witness, QsbError> {
        let (w_nums, tags) =
            check_disclosure(&sol.entries).map_err(|e| QsbError::Solution(e.to_string()))?;
        if tags != sol.tags || w_nums != sol.w_nums {
            return Err(QsbError::Solution(
                "tags-87 solution tags/numbers do not match schedule".into(),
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
                .ok_or_else(|| QsbError::Solution("tags-87 entry out of range".into()))?;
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
                .ok_or_else(|| QsbError::Solution("tags-87 tag out of range".into()))?;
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
        // W[33..37]: tag_4..tag_0 (5 slots deeper than pool boundary to prevent pool-boundary swap)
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

    /// Assemble a single-input spend transaction and pass it through the consensus + standardness gate
    /// ([`verify_tags_87_as`]) before returning it.
    pub fn assemble_as(
        &self,
        tx: &Transaction,
        funding: &Funding,
        sol: &Tags87Solution,
        mode: SpendMode,
    ) -> Result<Transaction, QsbError> {
        let mut signed = tx.clone();
        let witness = self.assemble_witness(&signed, 0, funding.amount(), sol)?;
        let input = signed
            .input
            .first_mut()
            .ok_or_else(|| QsbError::Shape("no input".into()))?;
        input.witness = witness;
        crate::gate::verify_tags_87_as(&self.public, funding, &signed, mode)?;
        Ok(signed)
    }

    /// Assemble a `fresh` single-input spend and pass it through the gate.
    pub fn assemble(
        &self,
        tx: &Transaction,
        funding: &Funding,
        sol: &Tags87Solution,
    ) -> Result<Transaction, QsbError> {
        self.assemble_as(tx, funding, sol, SpendMode::Fresh)
    }
}

#[inline]
fn select_bit(mut x: u64, mut k: usize) -> usize {
    while k > 0 {
        x &= x - 1;
        k -= 1;
    }
    x.trailing_zeros() as usize
}

/// Evaluate the asymmetric deferred post-tag `g = 5` schedule `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]`
/// on gate-indexed openings `entries[0..9]` in pool `0..84`. Returns `(tags[0..5], w_nums[0..9])`.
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

    // Group 1 — P2(0, 1) (ab = 0)
    let r1 = take_elem(&mut mask, &mut plen, entries[1])?;
    let w1 = r1 + 3;
    let r0 = take_elem(&mut mask, &mut plen, entries[0])?;
    let w0 = r0 + 2;
    w[0] = w0;
    w[1] = w1;
    let ta = i64::try_from(w0.abs_diff(w1)).ok()?;

    // Group 2 — F3sf(2, 3, 4) (ab = 1): immediate tag(0) from |w3 - w4| - 2, deferred tb = w2
    let r4 = take_elem(&mut mask, &mut plen, entries[4])?;
    let w4 = r4 + 6;
    let r3 = take_elem(&mut mask, &mut plen, entries[3])?;
    let w3 = r3 + 5;
    let r2 = take_elem(&mut mask, &mut plen, entries[2])?;
    let w2 = r2 + 4;
    w[2] = w2;
    w[3] = w3;
    w[4] = w4;
    let d34 = i64::try_from(w3.abs_diff(w4)).ok()?;
    tags[0] = take_rank(&mut mask, &mut plen, d34 - 2)?;
    let tb = i64::try_from(w2).ok()?;

    // Group 3 — F21(5, 6, 7) (ab = 2): immediate tag(1) from w7 - 4, deferred tc = |w5 - w6|
    let r7 = take_elem(&mut mask, &mut plen, entries[7])?;
    let w7 = r7 + 7;
    let r6 = take_elem(&mut mask, &mut plen, entries[6])?;
    let w6 = r6 + 6;
    let r5 = take_elem(&mut mask, &mut plen, entries[5])?;
    let w5 = r5 + 5;
    w[5] = w5;
    w[6] = w6;
    w[7] = w7;
    tags[1] = take_rank(&mut mask, &mut plen, i64::try_from(w7).ok()? - 4)?;
    let tc = i64::try_from(w5.abs_diff(w6)).ok()?;

    // Group 4 — F1(8) (ab = 3)
    let r8 = take_elem(&mut mask, &mut plen, entries[8])?;
    w[8] = r8 + 3;

    // Deferred tags LIFO: tc - 2, tb - 1, ta
    tags[2] = take_rank(&mut mask, &mut plen, tc - 2)?;
    tags[3] = take_rank(&mut mask, &mut plen, tb - 1)?;
    tags[4] = take_rank(&mut mask, &mut plen, ta)?;

    Some((tags, w))
}

/// Inverse of [`eval_schedule`]: recover the 9 pool entries and 5 tags from witness numbers `w_nums[0..9]`
/// (as carried in `W[43..51]`), simulating the script's exact `OP_ROLL` sequence on `0..84`.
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

    // P2(0, 1)
    entries[1] = take_at(&mut pool, wi(1)? - 3)?;
    entries[0] = take_at(&mut pool, wi(0)? - 2)?;
    let ta = i64::try_from(w_nums[0].abs_diff(w_nums[1])).ok()?;

    // F3sf(2, 3, 4)
    entries[4] = take_at(&mut pool, wi(4)? - 6)?;
    entries[3] = take_at(&mut pool, wi(3)? - 5)?;
    entries[2] = take_at(&mut pool, wi(2)? - 4)?;
    let d34 = i64::try_from(w_nums[3].abs_diff(w_nums[4])).ok()?;
    tags[0] = take_at(&mut pool, d34 - 2)?;
    let tb = wi(2)?;

    // F21(5, 6, 7)
    entries[7] = take_at(&mut pool, wi(7)? - 7)?;
    entries[6] = take_at(&mut pool, wi(6)? - 6)?;
    entries[5] = take_at(&mut pool, wi(5)? - 5)?;
    tags[1] = take_at(&mut pool, wi(7)? - 4)?;
    let tc = i64::try_from(w_nums[5].abs_diff(w_nums[6])).ok()?;

    // F1(8)
    entries[8] = take_at(&mut pool, wi(8)? - 3)?;

    // Deferred tags LIFO: tc - 2, tb - 1, ta
    tags[2] = take_at(&mut pool, tc - 2)?;
    tags[3] = take_at(&mut pool, tb - 1)?;
    tags[4] = take_at(&mut pool, ta)?;

    Some((entries, tags))
}

/// Exact arrangement counter `mu` (capped at 2) over all `9! = 362,880` permutations of `entries`
/// for `[P2, F3sf, F21, F1]`, pruned immediately at each tag check.
#[allow(
    clippy::too_many_lines,
    reason = "unrolled 9! permutation enumeration with early pruning for exact mu <= 2"
)]
pub fn arrangements_cap2(entries: &[usize; H_GATES], tags: &[usize; G_TAGS]) -> u32 {
    if entries.iter().chain(tags.iter()).any(|&idx| idx >= N_POOL) {
        return 0;
    }
    let mut tag_mask = 0u128;
    for &t in tags {
        tag_mask |= 1u128 << t;
    }
    if tag_mask.count_ones() != 5 {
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
        let u1 = 1u16 << i1;
        for (i0, &e0) in entries.iter().enumerate() {
            if (u1 >> i0) & 1 != 0 {
                continue;
            }
            let Some((r0, m2)) = take_e(m1, e0) else {
                continue;
            };
            let ta = (i64::try_from(r0 + 2).unwrap_or(0) - w1).abs();
            let u2 = u1 | (1u16 << i0);
            for (i4, &e4) in entries.iter().enumerate() {
                if (u2 >> i4) & 1 != 0 {
                    continue;
                }
                let Some((r4, m3)) = take_e(m2, e4) else {
                    continue;
                };
                let w4 = i64::try_from(r4 + 6).unwrap_or(0);
                let u3 = u2 | (1u16 << i4);
                for (i3, &e3) in entries.iter().enumerate() {
                    if (u3 >> i3) & 1 != 0 {
                        continue;
                    }
                    let Some((r3, m4)) = take_e(m3, e3) else {
                        continue;
                    };
                    let w3 = i64::try_from(r3 + 5).unwrap_or(0);
                    let d34 = (w3 - w4).abs();
                    if d34 < 2 {
                        continue;
                    }
                    let u4 = u3 | (1u16 << i3);
                    for (i2, &e2) in entries.iter().enumerate() {
                        if (u4 >> i2) & 1 != 0 {
                            continue;
                        }
                        let Some((r2, m5)) = take_e(m4, e2) else {
                            continue;
                        };
                        let w2 = i64::try_from(r2 + 4).unwrap_or(0);
                        let Some((m6, rt1)) = take_t(m5, N_POOL - 5, d34 - 2, tag_mask) else {
                            continue;
                        };
                        let tb = w2;
                        let u5 = u4 | (1u16 << i2);
                        for (i7, &e7) in entries.iter().enumerate() {
                            if (u5 >> i7) & 1 != 0 {
                                continue;
                            }
                            let Some((r7, m7)) = take_e(m6, e7) else {
                                continue;
                            };
                            let w7 = i64::try_from(r7 + 7).unwrap_or(0);
                            let u6 = u5 | (1u16 << i7);
                            for (i6, &e6) in entries.iter().enumerate() {
                                if (u6 >> i6) & 1 != 0 {
                                    continue;
                                }
                                let Some((r6, m8)) = take_e(m7, e6) else {
                                    continue;
                                };
                                let w6 = i64::try_from(r6 + 6).unwrap_or(0);
                                let u7 = u6 | (1u16 << i6);
                                for (i5, &e5) in entries.iter().enumerate() {
                                    if (u7 >> i5) & 1 != 0 {
                                        continue;
                                    }
                                    let Some((r5, m9)) = take_e(m8, e5) else {
                                        continue;
                                    };
                                    let w5 = i64::try_from(r5 + 5).unwrap_or(0);
                                    let Some((m10, rt2)) = take_t(m9, N_POOL - 9, w7 - 4, rt1)
                                    else {
                                        continue;
                                    };
                                    let tc = (w5 - w6).abs();
                                    let u8 = u7 | (1u16 << i5);
                                    let i8 = (!u8).trailing_zeros() as usize;
                                    let Some((_, m11)) = take_e(m10, entries[i8]) else {
                                        continue;
                                    };
                                    let Some((m12, rt3)) = take_t(m11, N_POOL - 11, tc - 2, rt2)
                                    else {
                                        continue;
                                    };
                                    let Some((m13, rt4)) = take_t(m12, N_POOL - 12, tb - 1, rt3)
                                    else {
                                        continue;
                                    };
                                    let Some((_, rt5)) = take_t(m13, N_POOL - 13, ta, rt4) else {
                                        continue;
                                    };
                                    if rt5 == 0 {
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
    }
    found
}

/// Release-gate disclosure check for `tags-87`: verifies 9 distinct pool entries in `0..84`, valid
/// `[P2, F3sf, F21, F1]` tag schedule, and exact `mu == 1`. Returns `(w_nums, tags)`.
pub fn check_disclosure(
    entries: &[usize],
) -> Result<([usize; H_GATES], [usize; G_TAGS]), QsbError> {
    let arr: [usize; H_GATES] = entries
        .try_into()
        .map_err(|_| QsbError::Gate("tags-87 expects 9 entries".into()))?;
    let mut seen = 0u128;
    for &e in &arr {
        if e >= N_POOL || (seen >> e) & 1 != 0 {
            return Err(QsbError::Gate(
                "tags-87 entries out of range or repeated".into(),
            ));
        }
        seen |= 1u128 << e;
    }
    let (tags, w_nums) =
        eval_schedule(&arr).ok_or_else(|| QsbError::Gate("tags-87 schedule failed".into()))?;
    if arrangements_cap2(&arr, &tags) != 1 {
        return Err(QsbError::Gate(
            "tags-87 selection does not leave exactly one arrangement".into(),
        ));
    }
    Ok((w_nums, tags))
}

/// Standardness bounds check helper for a `tags-87` witness (excluding `witnessScript`).
pub(crate) fn check_witness_standard(script: &[u8], items: &[&[u8]]) -> Result<(), QsbError> {
    if script.len() > MAX_STANDARD_P2WSH_SCRIPT
        || items.len() > MAX_STANDARD_P2WSH_ITEMS
        || items.iter().any(|x| x.len() > MAX_STANDARD_P2WSH_ITEM)
    {
        return Err(QsbError::Gate("the witness is not standard".into()));
    }
    if items.len() != WITNESS_STACK_ITEMS {
        return Err(QsbError::Gate(format!(
            "tags-87 witness has {} items, expected {WITNESS_STACK_ITEMS}",
            items.len()
        )));
    }
    Ok(())
}

// ================================================================================================
// Native Search (Mode-5 `nLockTime` & `0x81` `nSequence` consolidation)
// ================================================================================================

/// Result of a `Tags87Lock` search.
#[derive(Debug, Clone)]
pub struct Tags87Found {
    pub tx: Transaction,
    pub k: u64,
    pub sol: Tags87Solution,
}

/// Resumable multi-epoch options for [`grind_with_options`], preventing single-epoch `2^31`
/// exhaustion on production `tags-87` `0x81` (`AnyoneCanPaySequence`) spends.
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Grind87Options {
    /// First epoch index to search (`0` for a fresh grind; increment to resume).
    pub start_epoch: u64,
    /// Maximum number of epochs to search (`>= 1`).
    pub max_epochs: u64,
    /// Optional safe past block height (`< 500_000_000`) allowing zero-`OP_RETURN` `0x81`
    /// grinds to iterate across epochs `1..=max_safe_locktime` using already-mined heights
    /// if epoch `0` exhausts all `2^31` `nSequence` values.
    pub max_safe_locktime: Option<u32>,
}

#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
impl Default for Grind87Options {
    fn default() -> Self {
        Self {
            start_epoch: 0,
            max_epochs: 1024,
            max_safe_locktime: None,
        }
    }
}

/// Multi-threaded Mode-5 (`nLockTime` at `pre.len() - 8`) or `0x81` (`nSequence` at `pre.len() - 44`)
/// grinder for `Tags87Lock`. Uses 2-lane register-resident SHA-NI on x86-64 and 4-lane `EpochFast` elsewhere,
/// returning the deterministic lowest-`k` solution across threads.
///
/// See [`grind_with_options`] for epoch limits and single-epoch non-resalted `0x81` behavior.
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
#[allow(
    clippy::too_many_arguments,
    reason = "delegates to grind_with_options with safe defaults"
)]
pub fn grind(
    lock: &Tags87Lock,
    base_tx: &Transaction,
    input_idx: usize,
    amount: u64,
    search_seed: &[u8; 32],
    slot_mode: crate::tags_v2::GrindSlot,
    control: &crate::search::Control,
    threads: usize,
) -> Result<Tags87Found, QsbError> {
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
        Grind87Options {
            start_epoch: 0,
            max_epochs,
            max_safe_locktime: None,
        },
        control,
        threads,
    )
}

/// Resumable multi-epoch grinder for `Tags87Lock`, supporting both `OP_RETURN`-salted multi-epoch
/// `0x81` spends and locktime-safe past-height fallback (`max_safe_locktime < 500_000_000`),
/// returning the deterministic lowest-`k` solution across threads.
///
/// Epoch limits:
/// - `Mode5LockTime`: requires `sighash_type == 0x01`, all inputs final (`Sequence::MAX`), and a
///   trailing 0-sat 34-byte `OP_RETURN <32 B>` salt output; re-salts every `EpochWidth::Bits28`
///   (`2^28`) tries.
/// - `AnyoneCanPaySequence` with a trailing 0-sat 34-byte `OP_RETURN <32 B>` salt output: requires
///   `sighash_type == 0x81` and `lock_time == 0`; re-salts across epochs capped at
///   `EpochWidth::Bits28` (`2^28`) tries per epoch to match the proven two-level width.
/// - `AnyoneCanPaySequence` without a trailing `OP_RETURN` (single-epoch non-resalted `0x81`, e.g.,
///   zero-`OP_RETURN` multi-input consolidation, or past-height `max_safe_locktime` fallback):
///   searches up to `2^31` `nSequence` values (`0x8000_0000 | k`) per epoch without mutating
///   outputs; this non-resalted `2^31` range is outside the multi-epoch `B = 2^28` re-salted bound.
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
#[allow(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "multi-threaded hot-loop grinder keeps per-epoch state and single-bank verification inline"
)]
pub fn grind_with_options(
    lock: &Tags87Lock,
    base_tx: &Transaction,
    input_idx: usize,
    amount: u64,
    search_seed: &[u8; 32],
    slot_mode: crate::tags_v2::GrindSlot,
    opts: Grind87Options,
    control: &crate::search::Control,
    threads: usize,
) -> Result<Tags87Found, QsbError> {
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

    let mode5_width = crate::spend::EpochWidth::for_kind(LockKind::Tags87);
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
        let winner: Mutex<Option<(u64, u32, Tags87Solution)>> = Mutex::new(None);
        let chunk_size = 1u64 << 18;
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
                                let (te, ts) = id_parts(tid);
                                entries[tight_g] = te;
                                signs[tight_g] = ts;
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
                                }

                                for g in 0..H_GATES {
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
                                    entries[g] = ent;
                                    signs[g] = sgn;
                                }

                                let Some((tags, w_nums)) = eval_schedule(&entries) else {
                                    return false;
                                };
                                if arrangements_cap2(&entries, &tags) != 1 {
                                    return false;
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
                                            Tags87Solution {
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
            return Ok(Tags87Found {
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
    use crate::gate::tags_87_discloses_picks;
    use crate::interp::{verify_input, Flags};
    use crate::kind::{test_lengths, Family};
    use crate::spend::{Funding, SpendTemplate};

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
    fn prod_script_size_ops_alignment_proven_and_vsize() {
        let lock = Tags87Lock::from_key(&VaultKey([0x11; 32]), Tags87Layout::prod()).unwrap();
        let p = lock.public();
        assert_eq!(p.script.len(), 2_103, "tags-87 must be 2,103 B");
        assert_eq!(count_ops(&p.script).unwrap(), 201, "must be 201 ops");
        assert_eq!(p.coms.len(), N_POOL);

        // Proven script rebuild must match byte-for-byte on both production and test lengths.
        assert_eq!(
            lock.proven_script_pubkey().unwrap().as_slice(),
            p.script_pubkey().as_slice()
        );
        let test_lock =
            Tags87Lock::from_key(&VaultKey([0x22; 32]), test_lengths::tags_87()).unwrap();
        assert_eq!(test_lock.public().script.len(), 2_103);
        assert_eq!(count_ops(&test_lock.public().script).unwrap(), 201);
        assert_eq!(
            test_lock.proven_script_pubkey().unwrap().as_slice(),
            test_lock.public().script_pubkey().as_slice()
        );

        // Verify both D_6 (tight gate) and D_9 (hub) align to pre_len % 64 == 52 (slot = 44, q = 11, r = 0).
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
        let pre9 = crate::tx::bip143_preimage(
            &tx,
            0,
            &p.script[p.code_offsets[H_GATES]..],
            funding.amount(),
            u32::from(SIGHASH_ALL),
        )
        .unwrap();
        assert_eq!(pre6.len(), 244);
        assert_eq!(pre9.len(), 180);
        assert_eq!(pre6.len() % 64, 52);
        assert_eq!(pre9.len() % 64, 52);

        // Check worst-case spend vsize bound (~1,142 vB for 1 P2WPKH + 34 B OP_RETURN).
        let p2wpkh: Vec<u8> = [0x00, 0x14].into_iter().chain([0x44; 20]).collect();
        let vsize = p.spend_vsize(&[&p2wpkh]);
        assert!(
            (1_138..=1_148).contains(&vsize),
            "expected ~1,142 vB, got {vsize}"
        );
    }

    #[test]
    fn schedule_round_trip_and_mu1_acceptance() {
        // Out-of-range and duplicate entries must be rejected.
        assert!(check_disclosure(&[0, 1, 2, 3, 4, 5, 6, 7, 84]).is_err());
        assert!(check_disclosure(&[0, 1, 2, 3, 4, 5, 6, 7, 7]).is_err());
        assert!(check_disclosure(&[0, 1, 2, 3, 4, 5, 6, 7]).is_err());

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
        let mut found_mu1 = 0usize;
        let mut found_mu_gt1 = 0usize;
        for _ in 0..200 {
            for i in 0..H_GATES {
                let j = i + usize::try_from(next() % (N_POOL - i) as u64).unwrap();
                pool.swap(i, j);
            }
            let entries: [usize; H_GATES] = pool[..H_GATES].try_into().unwrap();
            if let Some((tags, w_nums)) = eval_schedule(&entries) {
                found_valid += 1;
                assert_eq!(entries_of(&w_nums), Some((entries, tags)));
                let mu = arrangements_cap2(&entries, &tags);
                if mu == 1 {
                    found_mu1 += 1;
                    assert_eq!(check_disclosure(&entries).unwrap(), (w_nums, tags));
                } else {
                    found_mu_gt1 += 1;
                    assert!(check_disclosure(&entries).is_err());
                }
            }
        }
        assert!(
            found_valid >= 110,
            "expected ~68% valid, got {found_valid}/200"
        );
        assert!(found_mu1 >= 60, "expected ~43% mu=1, got {found_mu1}/200");
        assert!(
            found_mu_gt1 >= 20,
            "expected ~24% mu>=2, got {found_mu_gt1}/200"
        );
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn tags_87_spend_and_negative_tampers() {
        use crate::spend::SearchSeed;
        use crate::tags_v2::GrindSlot;

        let key = VaultKey([0x77; 32]);
        let lock = Tags87Lock::from_key(&key, test_lengths::tags_87()).unwrap();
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
        // match_tx must reproduce the exact solution on the found tx.
        assert_eq!(
            lock.match_tx(&found.tx, 0, funding.amount()).unwrap(),
            Some(found.sol.clone())
        );

        let signed = lock
            .assemble_as(&found.tx, &funding, &found.sol, SpendMode::TwoLevel)
            .unwrap();
        verify_core26(&signed, 0, &spk, funding.amount());

        // Disclosure picks check matches.
        let picks: Vec<(usize, i8)> = found
            .sol
            .entries
            .iter()
            .copied()
            .zip(found.sol.signs)
            .collect();
        assert!(tags_87_discloses_picks(
            &lock.public().layout,
            &signed,
            funding.amount(),
            &picks,
        ));
        let mut wrong_picks = picks;
        wrong_picks[0].1 = -wrong_picks[0].1;
        assert!(!tags_87_discloses_picks(
            &lock.public().layout,
            &signed,
            funding.amount(),
            &wrong_picks,
        ));

        // Adversarial negative tampers:
        let orig_wit: Vec<Vec<u8>> = signed.input[0].witness.iter().map(<[u8]>::to_vec).collect();
        assert_eq!(orig_wit.len(), WITNESS_STACK_ITEMS + 1);

        // 1. Truncated T_6 (W[19]): OP_SIZE OP_PICK picks wrong stack slot.
        {
            let mut bad = signed.clone();
            let mut w = orig_wit.clone();
            w[19].pop();
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err());
        }
        // 2. Flipped bit in tag_0 (W[37]).
        {
            let mut bad = signed.clone();
            let mut w = orig_wit.clone();
            w[37][0] ^= 0x01;
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err());
        }
        // 3. Swapped pubkeys B_0 (W[28]) <-> B_1 (W[27]).
        {
            let mut bad = signed.clone();
            let mut w = orig_wit.clone();
            w.swap(27, 28);
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err());
        }
        // 4. Non-empty Dummy (W[6]): violates NULLDUMMY.
        {
            let mut bad = signed.clone();
            let mut w = orig_wit.clone();
            w[6] = vec![0x01];
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err());
        }
        // 5. Forged m = 14 at W[22]: violates CLEANSTACK.
        {
            let mut bad = signed.clone();
            let mut w = orig_wit;
            w[22] = encode_num(14);
            bad.input[0].witness = Witness::from_slice(&w);
            assert!(verify_input(&bad, 0, &spk, funding.amount(), Flags::STANDARD).is_err());
        }
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn tags_87_0x81_multi_input_consolidation() {
        use crate::tags_v2::GrindSlot;

        let mut layout = test_lengths::tags_87();
        layout.sighash_type = SIGHASH_ALL_ANYONECANPAY;
        let lock0 = Tags87Lock::from_key(&VaultKey([0x81; 32]), layout.clone()).unwrap();
        let lock1 = Tags87Lock::from_key(&VaultKey([0x82; 32]), layout).unwrap();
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

    /// Regression test for the margin-0 deferred-tag pool-boundary swap in `tags-87`:
    /// When `tc = |w5 - w6| = 75 = (top - 1) + pool` at `check_tag(2)`, a margin-0 stack
    /// let an attacker set `W_tag2 = RIPEMD160(pool[last])` (zero secret knowledge) and pass
    /// the tag check. With `Tag(4..0)` placed 5 slots deeper (below `A_4..A_8`), `tc = 75`
    /// rolls `A_8` instead of `Tag(2)` and `verify_input` must reject the spend.
    #[test]
    fn tags_87_rejects_deferred_tag_pool_boundary_swap() {
        let key = VaultKey([0x77; 32]);
        let lock = Tags87Lock::from_key(&key, test_lengths::tags_87()).unwrap();
        let spk = lock.public().script_pubkey();
        let funding = dummy_funding(spk.clone(), 500_000, 14);
        let dest = TxOut {
            value: Amount::from_sat(490_000),
            script_pubkey: ScriptBuf::from_bytes(
                [0x00, 0x14].into_iter().chain([0x68; 20]).collect(),
            ),
        };
        let tpl = SpendTemplate::for_funding(Family::Pins, &funding, vec![dest.clone()])
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap();
        let tx = tpl.tx_with(&[0x66; 32], 12345);
        let sh = lock.public.layout.sighash_type;

        // Build a witness where every Phase 1–3 check (owner_sig, all 9 openings, tag_0, tag_1,
        // tag_3, tag_4) is valid, except Group 3 picks r6 = 74 (w6 = 80) and r5 = 0 (w5 = 5) so
        // `tc = |w5 - w6| = 75 = (top - 1) + pool`, and W_tag2 = RIPEMD160(pool[last]) (public!).
        let make_sigma = |idx: usize| -> Vec<u8> {
            let mut sigma = Zeroizing::new([0u8; ec::DER_MAX]);
            let n = ec::der_into(&R, &lock.scalars[idx], sh, &mut sigma);
            sigma[..n].to_vec()
        };
        let make_tag = |idx: usize| -> Vec<u8> { sha256_bytes(&make_sigma(idx)).to_vec() };

        let build_case = |r6_pick: usize, forge_tag2: bool| {
            let mut pool: Vec<usize> = (0..N_POOL).collect();
            let mut entries = [0usize; H_GATES];
            let mut w_nums = [0usize; H_GATES];
            // P2(0, 1): r1 = 10 -> w1 = 13, r0 = 2 -> w0 = 4 -> ta = 9
            entries[1] = pool.remove(10);
            w_nums[1] = 13;
            entries[0] = pool.remove(2);
            w_nums[0] = 4;
            let ta = w_nums[0].abs_diff(w_nums[1]);
            // F3sf(2, 3, 4): r4 = 20 -> w4 = 26, r3 = 5 -> w3 = 10, r2 = 12 -> w2 = 16
            entries[4] = pool.remove(20);
            w_nums[4] = 26;
            entries[3] = pool.remove(5);
            w_nums[3] = 10;
            entries[2] = pool.remove(12);
            w_nums[2] = 16;
            let tag0 = pool.remove(w_nums[3].abs_diff(w_nums[4]) - 2);
            let tb = w_nums[2];
            // F21(5, 6, 7): r7 = 10 -> w7 = 17, r6 = r6_pick -> w6 = r6_pick + 6, r5 = 0 -> w5 = 5
            entries[7] = pool.remove(10);
            w_nums[7] = 17;
            entries[6] = pool.remove(r6_pick);
            w_nums[6] = r6_pick + 6;
            entries[5] = pool.remove(0);
            w_nums[5] = 5;
            let tag1 = pool.remove(w_nums[7] - 4);
            let tc = w_nums[5].abs_diff(w_nums[6]);
            // F1(8): r8 = 3 -> w8 = 6
            entries[8] = pool.remove(3);
            w_nums[8] = 6;
            assert_eq!(pool.len(), 73);
            let tag2_bytes = if forge_tag2 {
                assert_eq!(tc, 75);
                let pool_last_idx = pool.pop().unwrap();
                ripemd160::Hash::hash(&lock.public.coms[pool_last_idx])
                    .to_byte_array()
                    .to_vec()
            } else {
                make_tag(pool.remove(tc - 2))
            };
            let tag3 = pool.remove(tb - 1);
            let tag4 = pool.remove(ta);
            let sigmas: Vec<Vec<u8>> = entries.iter().map(|&e| make_sigma(e)).collect();
            (
                sigmas,
                w_nums,
                [
                    make_tag(tag0),
                    make_tag(tag1),
                    tag2_bytes,
                    make_tag(tag3),
                    make_tag(tag4),
                ],
            )
        };

        let assemble = |target_tx: &Transaction,
                        amount: u64,
                        script: &[u8],
                        sigmas: &[Vec<u8>],
                        w_nums: &[usize; H_GATES],
                        tags_bytes: &[Vec<u8>; G_TAGS]| {
            let owner_z =
                bip143_digest(target_tx, 0, script, amount, u32::from(SIGHASH_ALL)).unwrap();
            let owner_u = Zeroizing::new(U256::from_be_bytes(&lock.owner_sk).reduce());
            let owner_sig = ec::sign(&owner_u, &owner_z).unwrap();
            let mut w = Witness::new();
            w.push(&sigmas[8]);
            w.push([2u8; 33]);
            w.push(&sigmas[7]);
            w.push([2u8; 33]);
            w.push(&sigmas[6]);
            w.push([2u8; 33]);
            w.push([]);
            for i in (0..6).rev() {
                w.push(&sigmas[i]);
            }
            for &d in &lock.public.layout.d {
                w.push(vec![0u8; usize::from(d)]);
            }
            w.push(encode_num(15));
            for _ in 0..6 {
                w.push([2u8; 33]);
            }
            for _ in 0..4 {
                w.push([2u8; 33]);
            }
            // W[33..37]: tag_4..tag_0
            for j in (0..G_TAGS).rev() {
                w.push(&tags_bytes[j]);
            }
            for _ in 0..5 {
                w.push([2u8; 33]);
            }
            for i in (0..H_GATES).rev() {
                w.push(encode_num(i64::try_from(w_nums[i]).unwrap()));
            }
            w.push(&owner_sig);
            w.push(script);
            w
        };

        let (forged_sigmas, forged_wnums, forged_tags) = build_case(74, true);

        // 1. Full script rejects the tc = 75 boundary-swap witness (both interp and Core).
        let mut tx_forged = tx;
        tx_forged.input[0].witness = assemble(
            &tx_forged,
            funding.amount(),
            &lock.public.script,
            &forged_sigmas,
            &forged_wnums,
            &forged_tags,
        );
        assert!(
            verify_input(&tx_forged, 0, &spk, funding.amount(), Flags::STANDARD).is_err(),
            "margin-5 tag stack must reject tc = 75 pool-boundary swap"
        );
        let raw = bitcoin::consensus::encode::serialize(&tx_forged);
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
            "bitcoinconsensus must reject tc = 75 pool-boundary swap"
        );

        // 2. Phase 1–3 prefix harness (exact prefix of `lock.public.script` up through `check_tag(4)`,
        //    then drops remaining stack and pushes OP_1): passes for valid in-pool tc = 51, and
        //    rejects tc = 75 with W_tag2 = RIPEMD160(pool[last]) strictly inside `check_tag(2)`.
        let phase3_end = 35 + N_POOL * 21 + 120;
        assert_eq!(lock.public.script[phase3_end], OP_2DROP);
        let mut phase3_script = lock.public.script[..phase3_end].to_vec();
        // Remaining stack after Phase 3: 38 below items + 70 pool items = 108 items -> 54 OP_2DROP + OP_1.
        phase3_script.extend(std::iter::repeat_n(OP_2DROP, 54));
        phase3_script.push(OP_1);
        let p3_spk = p2wsh_script_pubkey(&phase3_script);
        let p3_funding = dummy_funding(p3_spk.clone(), 500_000, 15);
        let p3_tpl = SpendTemplate::for_funding(Family::Pins, &p3_funding, vec![dest])
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap();
        let p3_base = p3_tpl.tx_with(&[0x66; 32], 12345);

        // Positive control: valid in-pool tc = 51 (r6 = 50) passes Phase 1–3 cleanly.
        let (ok_sigmas, ok_wnums, ok_tags) = build_case(50, false);
        let mut p3_ok = p3_base.clone();
        p3_ok.input[0].witness = assemble(
            &p3_ok,
            p3_funding.amount(),
            &phase3_script,
            &ok_sigmas,
            &ok_wnums,
            &ok_tags,
        );
        verify_input(&p3_ok, 0, &p3_spk, p3_funding.amount(), Flags::STANDARD)
            .expect("valid in-pool deferred tags must pass Phase 1–3");

        // Negative: tc = 75 pool-boundary swap is rejected strictly inside Phase 3 `check_tag(2)`.
        let mut p3_bad = p3_base;
        p3_bad.input[0].witness = assemble(
            &p3_bad,
            p3_funding.amount(),
            &phase3_script,
            &forged_sigmas,
            &forged_wnums,
            &forged_tags,
        );
        assert!(
            verify_input(&p3_bad, 0, &p3_spk, p3_funding.amount(), Flags::STANDARD).is_err(),
            "Phase 1–3 prefix must reject tc = 75 pool-boundary swap inside check_tag(2)"
        );
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn tags_87_0x81_guards_and_multi_epoch_options() {
        use crate::tags_v2::GrindSlot;

        let mut layout = test_lengths::tags_87();
        layout.sighash_type = SIGHASH_ALL_ANYONECANPAY;
        let lock = Tags87Lock::from_key(&VaultKey([0x88; 32]), layout).unwrap();
        let funding = dummy_funding(lock.public().script_pubkey(), 500_000, 88);
        let dest = TxOut {
            value: Amount::from_sat(495_000),
            script_pubkey: ScriptBuf::from_bytes(
                [0x00, 0x14].into_iter().chain([0x66; 20]).collect(),
            ),
        };
        let tpl = SpendTemplate::for_kind(LockKind::Tags87, &funding, vec![dest]).unwrap();
        assert_eq!(tpl.width(), crate::spend::EpochWidth::Bits28);
        let base_tx = tpl.tx_with(&[0u8; 32], 0);
        let ctrl = crate::search::Control::new();

        // 1. Mode5LockTime rejected on 0x81 layout
        assert!(grind(
            &lock,
            &base_tx,
            0,
            funding.amount(),
            &[0x11; 32],
            GrindSlot::Mode5LockTime,
            &ctrl,
            2,
        )
        .is_err());

        // 2. Mode5LockTime rejected without trailing 0-sat 34-byte OP_RETURN salt
        let lock01 = Tags87Lock::from_key(&VaultKey([0x89; 32]), test_lengths::tags_87()).unwrap();
        let mut no_salt = base_tx.clone();
        no_salt.output.pop();
        assert!(grind(
            &lock01,
            &no_salt,
            0,
            funding.amount(),
            &[0x11; 32],
            GrindSlot::Mode5LockTime,
            &ctrl,
            2,
        )
        .is_err());

        // 3. Nonzero base_tx.lock_time rejected in AnyoneCanPaySequence
        let mut locked = base_tx.clone();
        locked.lock_time = LockTime::from_consensus(100);
        assert!(grind(
            &lock,
            &locked,
            0,
            funding.amount(),
            &[0x11; 32],
            GrindSlot::AnyoneCanPaySequence,
            &ctrl,
            2,
        )
        .is_err());

        // 4. Resumable multi-epoch grind_with_options starting at epoch 1 with OP_RETURN salt
        //    succeeds while keeping lock_time == ZERO!
        let found = grind_with_options(
            &lock,
            &base_tx,
            0,
            funding.amount(),
            &[0x22; 32],
            GrindSlot::AnyoneCanPaySequence,
            Grind87Options {
                start_epoch: 1,
                max_epochs: 8,
                max_safe_locktime: None,
            },
            &ctrl,
            4,
        )
        .unwrap();
        assert_eq!(found.tx.lock_time, LockTime::ZERO);
        assert!(found.k >= crate::spend::EpochWidth::Bits28.tries());
        assert!(found.k < 9 * crate::spend::EpochWidth::Bits28.tries());
        let mut signed = found.tx.clone();
        signed.input[0].witness = lock
            .assemble_witness(&signed, 0, funding.amount(), &found.sol)
            .unwrap();
        verify_core26(&signed, 0, &lock.public().script_pubkey(), funding.amount());
    }
}
