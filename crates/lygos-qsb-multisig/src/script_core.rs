//! Shared Zero-RIPEMD `H = 9` (`OP_15 CMSV + 3× CSV`) Bitcoin Script Compiler, Schedule Engine,
//! `μ ≤ K` Multiplicity Counter, Witness Assembler, and Multi-Core `hi36`/`hi32` Grinder.
//!
//! One single source of truth shared cleanly across [`crate::shamir_2of3`], [`crate::shamir_3of5`],
//! and [`crate::imm_ss`]. Supports both:
//! - [`HeaderPlacement::Leading`]: `OP_m <pk_0..pk_{n-1}> OP_n OP_CHECKMULTISIGVERIFY` at script
//!   start (single-bank `shamir-2of3` and `shamir-3of5`).
//! - [`HeaderPlacement::HubPostEndif`]: `OP_IF <C_Hot> OP_ELSE <pad_cold*OP_0> <C_Cold> OP_ENDIF
//!   OP_CODESEPARATOR` followed by `OP_m <pks> OP_n OP_CHECKMULTISIGVERIFY` in the Hub after the
//!   final `OP_CODESEPARATOR` (enabling stateless Pi-Zero SeedSigner verification on `ImmSS-2of3`
//!   with exact Dual-52 `D_6 = 372 B / D_9 = 308 B` and ZERO dependence of `D_0..D_9` on `C_Hot`).

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Mutex;

use bitcoin::absolute::LockTime;
use bitcoin::{Sequence, Transaction, Witness};
use lygos_qsb::ec;
use lygos_qsb::interp::{verify_input, Flags};
use lygos_qsb::pins::{
    MAX_STANDARD_P2WSH_ITEM, MAX_STANDARD_P2WSH_ITEMS, MAX_STANDARD_P2WSH_SCRIPT,
};
use lygos_qsb::predicate::{self, bounds, id_parts, lookup, signed_table, R as PQSB_R};
use lygos_qsb::script::{
    count_ops, encode_num, num, push, separators_after, MAX_OPS, OP_0, OP_1, OP_15, OP_2DROP,
    OP_2DUP, OP_3DUP, OP_ABS, OP_CHECKMULTISIGVERIFY, OP_CHECKSIGVERIFY, OP_CODESEPARATOR, OP_DROP,
    OP_ELSE, OP_ENDIF, OP_EQUALVERIFY, OP_HASH256, OP_IF, OP_PICK, OP_ROLL, OP_SHA256, OP_SIZE,
    OP_SUB,
};
use lygos_qsb::tags_h256::assert_zero_ripemd;
use lygos_qsb::tx::{bip143_digest, bip143_preimage, p2wsh_script_pubkey, SIGHASH_ALL};
use lygos_qsb::u256::U256;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use zeroize::Zeroizing;

use crate::{
    build_hi32_table, build_hi36_table, extract_hi36_u256, hash256_bytes, hi32_safe_bounds,
    hi36_safe_bounds, lookup_hi32_strict, lookup_hi36_strict, sha256_bytes, stealth_epoch_mask,
    stealth_epoch_sequence, validate_compressed_pubkey, FastPreimage4, MultisigError,
};

/// Number of PQSB Star Gates across all production `H = 9` locks.
pub const H9_GATES: usize = 9;

#[inline]
fn op_small_int(k: usize) -> Result<u8, MultisigError> {
    if !(1..=16).contains(&k) {
        return Err(MultisigError::Setup(format!(
            "unsupported multisig small int {k}"
        )));
    }
    Ok(OP_1 + (k as u8) - 1)
}

/// Deferred post-tag schedule for `H = 9` zero-RIPEMD scripts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum H9Schedule {
    /// Asymmetric `g = 5` (`[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]`): `shamir-2of3` & `shamir-3of5` `Turbo79`/`Tags87`.
    Tags87AsymG5,
    /// `g = 4` (`[P2(0,1), F21(2,3,4), P2(5,6), F1(7), F1(8)]`): `Tags85Fast` (`N=85` `2-of-3`, `N=81` `3-of-5`, `μ ≤ 4`).
    P2F21P2G4,
    /// `g = 5` (`[P2(0,1), P2(2,3), F21(4,5,6), P2(7,8)]`): `ImmSS-2of3` (`Balanced`, `FastCold`, `PhoneOnly`).
    ThreeLastPlainG5,
}

impl H9Schedule {
    /// Number of deferred tags (`5` or `4`).
    pub const fn g_tags(self) -> usize {
        match self {
            Self::Tags87AsymG5 | Self::ThreeLastPlainG5 => 5,
            Self::P2F21P2G4 => 4,
        }
    }
}

/// Placement of the classical `m-of-n` `OP_CHECKMULTISIGVERIFY` check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HeaderPlacement {
    /// Leading `OP_m <pks> OP_n OP_CHECKMULTISIGVERIFY` before the commitment pool (`shamir-2of3`, `shamir-3of5`).
    Leading,
    /// `OP_IF <hot> OP_ELSE <pad*OP_0> <cold> OP_ENDIF OP_CODESEPARATOR` with `OP_m <pks> OP_n CMSV`
    /// placed in the Hub after the final `OP_CODESEPARATOR` (`ImmSS-2of3`).
    HubPostEndif,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Lab9 {
    Sigma(usize),
    B(usize),
    Dummy,
    T(usize),
    M15,
    A(usize),
    Tag(usize),
    Idx(usize),
}

impl Lab9 {
    const fn is_pubkey(self) -> bool {
        matches!(self, Self::A(_) | Self::B(_))
    }
}

fn initial_below_h9(g_tags: usize) -> Vec<Lab9> {
    let mut b = Vec::with_capacity(47 + g_tags);
    for i in [8usize, 7, 6] {
        b.push(Lab9::Sigma(i));
        b.push(Lab9::B(i));
    }
    b.push(Lab9::Dummy);
    for i in (0..6).rev() {
        b.push(Lab9::Sigma(i));
    }
    for i in 0..H9_GATES {
        b.push(Lab9::T(i));
    }
    b.push(Lab9::M15);
    for i in (0..6).rev() {
        b.push(Lab9::B(i));
    }
    for i in 0..4 {
        b.push(Lab9::A(i));
    }
    // `m = 5` deferred-tag stack margin: `Tag(g-1..0)` sits strictly below `A(4..8)`.
    for j in (0..g_tags).rev() {
        b.push(Lab9::Tag(j));
    }
    for i in 4..H9_GATES {
        b.push(Lab9::A(i));
    }
    for i in (0..H9_GATES).rev() {
        b.push(Lab9::Idx(i));
    }
    b
}

/// Complete compile-time audit of a compiled `H = 9` zero-RIPEMD witnessScript.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScriptAudit {
    pub script_bytes: usize,
    pub consensus_ops: usize,
    pub dead_zone_hits: usize,
    pub zero_ripemd: bool,
    pub d_pre_lens: [usize; H9_GATES + 1],
}

/// Compiled `H = 9` witnessScript with audited offsets and geometry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuiltH9Script {
    pub script: Vec<u8>,
    pub code_offsets: [usize; H9_GATES + 1],
    pub audit: ScriptAudit,
    pub sched: H9Schedule,
    pub placement: HeaderPlacement,
    pub n_pool: usize,
    pub limits: [u8; H9_GATES],
}

fn push_m_of_n_cmsv(
    s: &mut Vec<u8>,
    m_thresh: usize,
    pks: &[[u8; 33]],
) -> Result<(), MultisigError> {
    if m_thresh == 0 || m_thresh > pks.len() || pks.len() > 16 {
        return Err(MultisigError::Setup(format!(
            "invalid {m_thresh}-of-{} multisig threshold",
            pks.len()
        )));
    }
    s.push(op_small_int(m_thresh)?);
    for pk in pks {
        s.extend(push(pk));
    }
    s.push(op_small_int(pks.len())?);
    s.push(OP_CHECKMULTISIGVERIFY);
    Ok(())
}

/// Emit the deterministic post-pool body (`pick phase + 9 star gates + hub + pad`).
///
/// For [`HeaderPlacement::HubPostEndif`], this exact byte sequence starts immediately after the
/// Post-ENDIF `OP_CODESEPARATOR`, so a stateless SeedSigner can reconstruct `D_0..D_9` from
/// `(n_pool, pks, sched, limits, pad_total)` with ZERO knowledge of `C_Hot` or `C_Cold`!
#[allow(clippy::too_many_arguments)]
fn emit_h9_body(
    s: &mut Vec<u8>,
    m_thresh: usize,
    pks: &[[u8; 33]],
    n_pool: usize,
    sched: H9Schedule,
    placement: HeaderPlacement,
    limits: [u8; H9_GATES],
    pad_total: usize,
) -> Result<usize, MultisigError> {
    let g_tags = sched.g_tags();
    if n_pool < H9_GATES + g_tags || n_pool > 127 {
        return Err(MultisigError::Setup(format!(
            "n_pool {n_pool} out of valid range"
        )));
    }
    if !(2..=76).contains(&pad_total) {
        return Err(MultisigError::Setup(format!(
            "pad_total {pad_total} outside 2..=76"
        )));
    }
    let mut below = initial_below_h9(g_tags);
    let mut pool = n_pool;
    let mut top = 0usize;

    let depth_of =
        |below: &[Lab9], pool: usize, top: usize, lab: Lab9| -> Result<i64, MultisigError> {
            let pos = below
                .iter()
                .position(|x| *x == lab)
                .ok_or_else(|| MultisigError::Setup(format!("missing stack label {lab:?}")))?;
            i64::try_from(top + pool + below.len() - 1 - pos)
                .map_err(|_| MultisigError::Setup("stack depth overflow".into()))
        };
    let roll_lab = |s: &mut Vec<u8>,
                    below: &mut Vec<Lab9>,
                    pool: usize,
                    top: &mut usize,
                    lab: Lab9|
     -> Result<(), MultisigError> {
        let d = depth_of(below, pool, *top, lab)?;
        s.extend(num(d));
        s.push(OP_ROLL);
        below.retain(|x| *x != lab);
        *top += 1;
        Ok(())
    };
    let check_open = |s: &mut Vec<u8>,
                      below: &[Lab9],
                      pool: &mut usize,
                      top: &mut usize,
                      gate: usize|
     -> Result<(), MultisigError> {
        s.push(OP_ROLL);
        *pool = pool
            .checked_sub(1)
            .ok_or_else(|| MultisigError::Setup("pool underflow".into()))?;
        let d = depth_of(below, *pool, *top, Lab9::Sigma(gate))?;
        s.extend(num(d));
        s.extend_from_slice(&[OP_PICK, OP_HASH256, OP_EQUALVERIFY]);
        *top = top
            .checked_sub(1)
            .ok_or_else(|| MultisigError::Setup("top underflow".into()))?;
        Ok(())
    };
    let check_tag = |s: &mut Vec<u8>,
                     below: &mut Vec<Lab9>,
                     pool: &mut usize,
                     top: &mut usize,
                     tid: usize|
     -> Result<(), MultisigError> {
        s.push(OP_ROLL);
        *pool = pool
            .checked_sub(1)
            .ok_or_else(|| MultisigError::Setup("pool underflow".into()))?;
        let d = depth_of(below, *pool, *top, Lab9::Tag(tid))?;
        s.extend(num(d));
        s.extend_from_slice(&[OP_ROLL, OP_SHA256, OP_EQUALVERIFY]);
        below.retain(|x| *x != Lab9::Tag(tid));
        *top = top
            .checked_sub(1)
            .ok_or_else(|| MultisigError::Setup("top underflow".into()))?;
        Ok(())
    };

    match sched {
        H9Schedule::Tags87AsymG5 => {
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(0))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(1))?;
            s.push(OP_2DUP);
            top += 2;
            check_open(s, &below, &mut pool, &mut top, 1)?;
            check_open(s, &below, &mut pool, &mut top, 0)?;
            s.extend_from_slice(&[OP_SUB, OP_ABS]);
            top -= 1;

            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(2))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(3))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(4))?;
            s.push(OP_3DUP);
            top += 3;
            check_open(s, &below, &mut pool, &mut top, 4)?;
            check_open(s, &below, &mut pool, &mut top, 3)?;
            check_open(s, &below, &mut pool, &mut top, 2)?;
            s.extend_from_slice(&[OP_SUB, OP_ABS]);
            top -= 1;
            check_tag(s, &mut below, &mut pool, &mut top, 0)?;

            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(5))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(6))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(7))?;
            s.push(OP_3DUP);
            top += 3;
            check_open(s, &below, &mut pool, &mut top, 7)?;
            check_open(s, &below, &mut pool, &mut top, 6)?;
            check_open(s, &below, &mut pool, &mut top, 5)?;
            check_tag(s, &mut below, &mut pool, &mut top, 1)?;
            s.extend_from_slice(&[OP_SUB, OP_ABS]);
            top -= 1;

            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(8))?;
            check_open(s, &below, &mut pool, &mut top, 8)?;

            check_tag(s, &mut below, &mut pool, &mut top, 2)?;
            check_tag(s, &mut below, &mut pool, &mut top, 3)?;
            check_tag(s, &mut below, &mut pool, &mut top, 4)?;
        }
        H9Schedule::ThreeLastPlainG5 => {
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(0))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(1))?;
            s.push(OP_2DUP);
            top += 2;
            check_open(s, &below, &mut pool, &mut top, 1)?;
            check_open(s, &below, &mut pool, &mut top, 0)?;
            s.extend_from_slice(&[OP_SUB, OP_ABS]);
            top -= 1;

            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(2))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(3))?;
            s.push(OP_2DUP);
            top += 2;
            check_open(s, &below, &mut pool, &mut top, 3)?;
            check_open(s, &below, &mut pool, &mut top, 2)?;
            s.extend_from_slice(&[OP_SUB, OP_ABS]);
            top -= 1;

            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(4))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(5))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(6))?;
            s.push(OP_3DUP);
            top += 3;
            check_open(s, &below, &mut pool, &mut top, 6)?;
            check_open(s, &below, &mut pool, &mut top, 5)?;
            check_open(s, &below, &mut pool, &mut top, 4)?;
            check_tag(s, &mut below, &mut pool, &mut top, 0)?;
            s.extend_from_slice(&[OP_SUB, OP_ABS]);
            top -= 1;

            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(7))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(8))?;
            s.push(OP_2DUP);
            top += 2;
            check_open(s, &below, &mut pool, &mut top, 8)?;
            check_open(s, &below, &mut pool, &mut top, 7)?;
            s.extend_from_slice(&[OP_SUB, OP_ABS]);
            top -= 1;

            for tid in 1..5 {
                check_tag(s, &mut below, &mut pool, &mut top, tid)?;
            }
        }
        H9Schedule::P2F21P2G4 => {
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(0))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(1))?;
            s.push(OP_2DUP);
            top += 2;
            check_open(s, &below, &mut pool, &mut top, 1)?;
            check_open(s, &below, &mut pool, &mut top, 0)?;
            s.extend_from_slice(&[OP_SUB, OP_ABS]);
            top -= 1;

            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(2))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(3))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(4))?;
            s.push(OP_3DUP);
            top += 3;
            check_open(s, &below, &mut pool, &mut top, 4)?;
            check_open(s, &below, &mut pool, &mut top, 3)?;
            check_open(s, &below, &mut pool, &mut top, 2)?;
            check_tag(s, &mut below, &mut pool, &mut top, 0)?;
            s.extend_from_slice(&[OP_SUB, OP_ABS]);
            top -= 1;

            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(5))?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(6))?;
            s.push(OP_2DUP);
            top += 2;
            check_open(s, &below, &mut pool, &mut top, 6)?;
            check_open(s, &below, &mut pool, &mut top, 5)?;
            s.extend_from_slice(&[OP_SUB, OP_ABS]);
            top -= 1;

            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(7))?;
            check_open(s, &below, &mut pool, &mut top, 7)?;
            roll_lab(s, &mut below, pool, &mut top, Lab9::Idx(8))?;
            check_open(s, &below, &mut pool, &mut top, 8)?;

            check_tag(s, &mut below, &mut pool, &mut top, 1)?;
            check_tag(s, &mut below, &mut pool, &mut top, 2)?;
            check_tag(s, &mut below, &mut pool, &mut top, 3)?;
        }
    }

    if top != 0 || pool != n_pool - H9_GATES - g_tags {
        return Err(MultisigError::Setup("post-pick stack mismatch".into()));
    }

    // Pad with `OP_0` (0 consensus ops) if `pool < need0` (e.g., `ImmSS` with `n_pool = 48..55`).
    let b0_pos = below
        .iter()
        .position(|x| *x == Lab9::B(0))
        .ok_or_else(|| MultisigError::Setup("missing B(0)".into()))?;
    let raw0 = isize::from(limits[0]) - isize::try_from(below.len() - b0_pos).unwrap_or(0);
    let sf0 = (raw0 & 1) != 0;
    let need0 = usize::try_from(raw0 - isize::from(sf0))
        .map_err(|_| MultisigError::Setup("gate 0 pool underflow".into()))?;
    if pool < need0 {
        s.extend(std::iter::repeat_n(OP_0, need0 - pool));
        pool = need0;
    }

    // Star Gates 0..9 + dead-zone audit over all 18 pubkeys `{A_0..8, B_0..8}`.
    let mut dz_hits = 0usize;
    for (g, &lim) in limits.iter().enumerate() {
        let bp = below
            .iter()
            .position(|x| *x == Lab9::B(g))
            .ok_or_else(|| MultisigError::Setup(format!("missing B({g})")))?;
        let raw = isize::from(lim) - isize::try_from(below.len() - bp).unwrap_or(0);
        let sf = (raw & 1) != 0;
        let tp = usize::try_from(raw - isize::from(sf))
            .map_err(|_| MultisigError::Setup(format!("gate {g} pool underflow")))?;
        if tp > pool {
            return Err(MultisigError::Setup(format!(
                "gate {g}: target pool {tp} > available {pool}"
            )));
        }
        let diff = pool - tp;
        if diff % 2 == 1 {
            s.push(OP_DROP);
        }
        s.extend(std::iter::repeat_n(OP_2DROP, diff / 2));
        pool = tp;

        let st_len = below.len() + pool + if sf { 2 } else { 1 };
        for (pos, lab) in below.iter().enumerate() {
            if lab.is_pubkey() {
                let dep = st_len - 1 - pos;
                if (64..=73).contains(&dep) {
                    dz_hits += 1;
                }
            }
        }
        if st_len - 1 - bp != usize::from(lim) {
            return Err(MultisigError::Setup(format!(
                "gate {g}: B({g}) depth mismatch"
            )));
        }

        if sf {
            let ds = depth_of(&below, pool, 0, Lab9::Sigma(g))?;
            s.extend(num(ds));
            s.push(OP_PICK);
            let dt = depth_of(&below, pool, 1, Lab9::T(g))?;
            s.extend(num(dt));
            s.extend_from_slice(&[OP_PICK, OP_SIZE, OP_PICK, OP_CHECKSIGVERIFY]);
            let da = depth_of(&below, pool, 1, Lab9::A(g))?;
            s.extend(num(da));
            s.extend_from_slice(&[OP_PICK, OP_CHECKSIGVERIFY]);
        } else {
            let dt = depth_of(&below, pool, 0, Lab9::T(g))?;
            s.extend(num(dt));
            s.extend_from_slice(&[OP_PICK, OP_SIZE, OP_PICK, OP_CHECKSIGVERIFY]);
            let ds = depth_of(&below, pool, 0, Lab9::Sigma(g))?;
            s.extend(num(ds));
            s.push(OP_PICK);
            let da = depth_of(&below, pool, 1, Lab9::A(g))?;
            s.extend(num(da));
            s.extend_from_slice(&[OP_PICK, OP_CHECKSIGVERIFY]);
        }
        if g + 1 < H9_GATES {
            s.push(OP_CODESEPARATOR);
        }
    }

    if pool % 2 == 1 {
        s.push(OP_DROP);
    }
    s.extend(std::iter::repeat_n(OP_2DROP, pool / 2));
    s.push(OP_CODESEPARATOR);

    // Hub: OP_15 CMSV + 3x CSV (+ Hub-CMSV when `HeaderPlacement::HubPostEndif`) + truthy pad.
    s.extend_from_slice(&[
        OP_15,
        OP_CHECKMULTISIGVERIFY,
        OP_CHECKSIGVERIFY,
        OP_CHECKSIGVERIFY,
        OP_CHECKSIGVERIFY,
    ]);
    if placement == HeaderPlacement::HubPostEndif {
        push_m_of_n_cmsv(s, m_thresh, pks)?;
    }

    let payload = vec![0x01u8; pad_total - 1];
    let pad_push = push(&payload);
    if pad_push.len() != pad_total {
        return Err(MultisigError::Setup(format!(
            "pad push len {} != requested {pad_total}",
            pad_push.len()
        )));
    }
    s.extend_from_slice(&pad_push);

    Ok(dz_hits)
}

/// Build ONLY the post-ENDIF `scriptCode` template (starting immediately after the Post-ENDIF
/// `OP_CODESEPARATOR`) and its 10 relative `code_offsets` for stateless SeedSigner verification.
pub fn build_post_endif_template(
    m_thresh: usize,
    pks: &[[u8; 33]],
    n_pool: usize,
    sched: H9Schedule,
    limits: [u8; H9_GATES],
    pad_total: usize,
) -> Result<(Vec<u8>, [usize; H9_GATES + 1]), MultisigError> {
    for (i, pk) in pks.iter().enumerate() {
        validate_compressed_pubkey(pk, &format!("pk[{i}]"))?;
    }
    let mut body = Vec::with_capacity(512);
    let dz = emit_h9_body(
        &mut body,
        m_thresh,
        pks,
        n_pool,
        sched,
        HeaderPlacement::HubPostEndif,
        limits,
        pad_total,
    )?;
    if dz != 0 {
        return Err(MultisigError::Setup(format!(
            "post-ENDIF template dead-zone hits {dz} != 0"
        )));
    }
    let seps = separators_after(&body)?;
    if seps.len() != H9_GATES {
        return Err(MultisigError::Setup(format!(
            "post-ENDIF template separator count {} != {H9_GATES}",
            seps.len()
        )));
    }
    let mut offsets = [0usize; H9_GATES + 1];
    for (i, &off) in seps.iter().enumerate() {
        offsets[i + 1] = off;
    }
    Ok((body, offsets))
}

/// Compile and strictly audit an `H = 9` zero-RIPEMD witnessScript.
#[allow(clippy::too_many_arguments)]
pub fn build_h9_script(
    m_thresh: usize,
    pks: &[[u8; 33]],
    coms_primary: &[[u8; 32]],
    coms_secondary: Option<&[[u8; 32]]>,
    sched: H9Schedule,
    placement: HeaderPlacement,
    limits: [u8; H9_GATES],
    pad_total: usize,
) -> Result<BuiltH9Script, MultisigError> {
    // Validate distinct real secp256k1 pubkeys (`H5`).
    let mut pk_set = HashSet::with_capacity(pks.len());
    for (i, pk) in pks.iter().enumerate() {
        validate_compressed_pubkey(pk, &format!("pk[{i}]"))?;
        if !pk_set.insert(*pk) {
            return Err(MultisigError::Setup(format!(
                "duplicate owner pubkey at index {i}"
            )));
        }
    }
    // Validate distinct commitments across all banks.
    let total_coms = coms_primary.len() + coms_secondary.map_or(0, <[[u8; 32]]>::len);
    let mut com_set = HashSet::with_capacity(total_coms);
    for c in coms_primary
        .iter()
        .chain(coms_secondary.into_iter().flatten())
    {
        if !com_set.insert(*c) {
            return Err(MultisigError::Setup(
                "duplicate commitment in multisig pool".into(),
            ));
        }
    }
    for &lim in &limits {
        let _ = bounds(lim)?;
    }

    let n_pool = coms_primary.len();
    let mut s = Vec::with_capacity(MAX_STANDARD_P2WSH_SCRIPT);

    if placement == HeaderPlacement::Leading {
        push_m_of_n_cmsv(&mut s, m_thresh, pks)?;
    }

    match (placement, coms_secondary) {
        (HeaderPlacement::HubPostEndif, Some(coms_cold)) => {
            let pad_cold = n_pool.checked_sub(coms_cold.len()).ok_or_else(|| {
                MultisigError::Setup("n_cold exceeds n_hot in dual-branch script".into())
            })?;
            s.push(OP_IF);
            for c in coms_primary.iter().rev() {
                s.extend(push(c));
            }
            s.push(OP_ELSE);
            s.extend(std::iter::repeat_n(OP_0, pad_cold));
            for c in coms_cold.iter().rev() {
                s.extend(push(c));
            }
            s.push(OP_ENDIF);
            // Post-ENDIF OP_CODESEPARATOR: strips C_Hot & C_Cold from all D_0..D_9!
            s.push(OP_CODESEPARATOR);
        }
        (HeaderPlacement::Leading, None) => {
            for c in coms_primary.iter().rev() {
                s.extend(push(c));
            }
        }
        _ => {
            return Err(MultisigError::Setup(
                "mismatched HeaderPlacement and secondary commitment bank".into(),
            ));
        }
    }

    let dz_hits = emit_h9_body(
        &mut s, m_thresh, pks, n_pool, sched, placement, limits, pad_total,
    )?;

    let script_bytes = s.len();
    if script_bytes > MAX_STANDARD_P2WSH_SCRIPT {
        return Err(MultisigError::Setup(format!(
            "script {script_bytes} B exceeds P2WSH standardness limit {MAX_STANDARD_P2WSH_SCRIPT} B"
        )));
    }
    let consensus_ops = count_ops(&s)?;
    if consensus_ops > MAX_OPS {
        return Err(MultisigError::Setup(format!(
            "script {consensus_ops} ops exceeds consensus limit {MAX_OPS}"
        )));
    }
    if dz_hits != 0 {
        return Err(MultisigError::Setup(format!(
            "dead-zone audit failed: {dz_hits} hits in [64..=73]"
        )));
    }
    assert_zero_ripemd(&s)?;

    let seps = separators_after(&s)?;
    let mut code_offsets = [0usize; H9_GATES + 1];
    match placement {
        HeaderPlacement::Leading => {
            if seps.len() != H9_GATES {
                return Err(MultisigError::Setup(format!(
                    "expected {H9_GATES} OP_CODESEPARATORs, got {}",
                    seps.len()
                )));
            }
            code_offsets[0] = 0;
            for (i, &off) in seps.iter().enumerate() {
                code_offsets[i + 1] = off;
            }
        }
        HeaderPlacement::HubPostEndif => {
            if seps.len() != H9_GATES + 1 {
                return Err(MultisigError::Setup(format!(
                    "expected {} OP_CODESEPARATORs (post-ENDIF + 9), got {}",
                    H9_GATES + 1,
                    seps.len()
                )));
            }
            for (i, &off) in seps.iter().enumerate() {
                code_offsets[i] = off;
            }
        }
    }

    let mut d_pre_lens = [0usize; H9_GATES + 1];
    for (dst, &off) in d_pre_lens.iter_mut().zip(&code_offsets) {
        let clen = script_bytes - off;
        *dst = 156 + bitcoin::VarInt::from(clen as u64).size() + clen;
    }

    Ok(BuiltH9Script {
        script: s,
        code_offsets,
        audit: ScriptAudit {
            script_bytes,
            consensus_ops,
            dead_zone_hits: dz_hits,
            zero_ripemd: true,
            d_pre_lens,
        },
        sched,
        placement,
        n_pool,
        limits,
    })
}

/// Compute all 10 BIP-143 sighash digests `D_0..D_9` for `script` and `code_offsets`.
pub fn bip143_digests_h9(
    script: &[u8],
    code_offsets: &[usize; H9_GATES + 1],
    tx: &Transaction,
    input_idx: usize,
    amount: u64,
) -> Result<[[u8; 32]; H9_GATES + 1], MultisigError> {
    let mut out = [[0u8; 32]; H9_GATES + 1];
    for (dst, &off) in out.iter_mut().zip(code_offsets) {
        let code = script
            .get(off..)
            .ok_or_else(|| MultisigError::Setup("code_offset out of bounds".into()))?;
        *dst = bip143_digest(tx, input_idx, code, amount, u32::from(SIGHASH_ALL))?;
    }
    Ok(out)
}

// ================================================================================================
// Schedule Forward Evaluator & Exact `μ ≤ K` Multiplicity Counter
// ================================================================================================

#[inline]
fn select_bit64(mut x: u64, r: u32) -> usize {
    for _ in 0..r {
        x &= x - 1;
    }
    x.trailing_zeros() as usize
}

#[inline]
fn select_bit128(m: u128, r: usize) -> usize {
    let lo = (m & u128::from(u64::MAX)) as u64;
    let lc = lo.count_ones() as usize;
    if r < lc {
        select_bit64(lo, r as u32)
    } else {
        let hi = (m >> 64) as u64;
        64 + select_bit64(hi, (r - lc) as u32)
    }
}

#[inline]
fn take_e(m: &mut u128, plen: &mut usize, e: usize) -> Option<usize> {
    if e >= 128 {
        return None;
    }
    let bit = 1u128 << e;
    if (*m & bit) == 0 {
        return None;
    }
    let r = (*m & (bit - 1)).count_ones() as usize;
    *m &= !bit;
    *plen -= 1;
    Some(r)
}

#[inline]
fn take_r(m: &mut u128, plen: &mut usize, idx: isize) -> Option<usize> {
    if idx < 0 {
        return None;
    }
    let u = usize::try_from(idx).ok()?;
    if u >= *plen {
        return None;
    }
    let e = select_bit128(*m, u);
    *m &= !(1u128 << e);
    *plen -= 1;
    Some(e)
}

#[inline]
fn take_t_chk(m: &mut u128, plen: &mut usize, idx: isize, allowed: &mut u128) -> bool {
    if idx < 0 {
        return false;
    }
    let Ok(u) = usize::try_from(idx) else {
        return false;
    };
    if u >= *plen {
        return false;
    }
    let e = select_bit128(*m, u);
    let bit = 1u128 << e;
    if (*allowed & bit) == 0 {
        return false;
    }
    *m &= !bit;
    *allowed &= !bit;
    *plen -= 1;
    true
}

/// Forward evaluation of an `H = 9` deferred-tag schedule.
/// Returns `(tags[0..g], w_nums[0..9])`.
pub fn eval_h9_schedule(
    sched: H9Schedule,
    n_pool: usize,
    entries: &[usize; H9_GATES],
) -> Option<(Vec<usize>, [usize; H9_GATES])> {
    let g_tags = sched.g_tags();
    if !(H9_GATES + g_tags..=127).contains(&n_pool) {
        return None;
    }
    let mut m = (1u128 << n_pool) - 1;
    let mut pl = n_pool;

    match sched {
        H9Schedule::Tags87AsymG5 => {
            let w1 = take_e(&mut m, &mut pl, entries[1])? + 3;
            let w0 = take_e(&mut m, &mut pl, entries[0])? + 2;
            let ta = w0.abs_diff(w1) as isize;

            let w4 = take_e(&mut m, &mut pl, entries[4])? + 6;
            let w3 = take_e(&mut m, &mut pl, entries[3])? + 5;
            let w2 = take_e(&mut m, &mut pl, entries[2])? + 4;
            let t0 = take_r(&mut m, &mut pl, w3.abs_diff(w4) as isize - 2)?;
            let tb = w2 as isize;

            let w7 = take_e(&mut m, &mut pl, entries[7])? + 7;
            let w6 = take_e(&mut m, &mut pl, entries[6])? + 6;
            let w5 = take_e(&mut m, &mut pl, entries[5])? + 5;
            let t1 = take_r(&mut m, &mut pl, w7 as isize - 4)?;
            let tc = w5.abs_diff(w6) as isize;

            let w8 = take_e(&mut m, &mut pl, entries[8])? + 3;
            let t2 = take_r(&mut m, &mut pl, tc - 2)?;
            let t3 = take_r(&mut m, &mut pl, tb - 1)?;
            let t4 = take_r(&mut m, &mut pl, ta)?;
            Some((
                vec![t0, t1, t2, t3, t4],
                [w0, w1, w2, w3, w4, w5, w6, w7, w8],
            ))
        }
        H9Schedule::ThreeLastPlainG5 => {
            let w1 = take_e(&mut m, &mut pl, entries[1])? + 3;
            let w0 = take_e(&mut m, &mut pl, entries[0])? + 2;
            let ta = w0.abs_diff(w1) as isize;

            let w3 = take_e(&mut m, &mut pl, entries[3])? + 4;
            let w2 = take_e(&mut m, &mut pl, entries[2])? + 3;
            let tb = w2.abs_diff(w3) as isize;

            let w6 = take_e(&mut m, &mut pl, entries[6])? + 7;
            let w5 = take_e(&mut m, &mut pl, entries[5])? + 6;
            let w4 = take_e(&mut m, &mut pl, entries[4])? + 5;
            let t0 = take_r(&mut m, &mut pl, w6 as isize - 4)?;
            let tc = w4.abs_diff(w5) as isize;

            let w8 = take_e(&mut m, &mut pl, entries[8])? + 6;
            let w7 = take_e(&mut m, &mut pl, entries[7])? + 5;
            let td = w7.abs_diff(w8) as isize;

            let t1 = take_r(&mut m, &mut pl, td - 3)?;
            let t2 = take_r(&mut m, &mut pl, tc - 2)?;
            let t3 = take_r(&mut m, &mut pl, tb - 1)?;
            let t4 = take_r(&mut m, &mut pl, ta)?;
            Some((
                vec![t0, t1, t2, t3, t4],
                [w0, w1, w2, w3, w4, w5, w6, w7, w8],
            ))
        }
        H9Schedule::P2F21P2G4 => {
            let w1 = take_e(&mut m, &mut pl, entries[1])? + 3;
            let w0 = take_e(&mut m, &mut pl, entries[0])? + 2;
            let ta = w0.abs_diff(w1) as isize;

            let w4 = take_e(&mut m, &mut pl, entries[4])? + 6;
            let w3 = take_e(&mut m, &mut pl, entries[3])? + 5;
            let w2 = take_e(&mut m, &mut pl, entries[2])? + 4;
            let t0 = take_r(&mut m, &mut pl, w4 as isize - 3)?;
            let tb = w2.abs_diff(w3) as isize;

            let w6 = take_e(&mut m, &mut pl, entries[6])? + 5;
            let w5 = take_e(&mut m, &mut pl, entries[5])? + 4;
            let tc = w5.abs_diff(w6) as isize;

            let w7 = take_e(&mut m, &mut pl, entries[7])? + 3;
            let w8 = take_e(&mut m, &mut pl, entries[8])? + 3;

            let t1 = take_r(&mut m, &mut pl, tc - 2)?;
            let t2 = take_r(&mut m, &mut pl, tb - 1)?;
            let t3 = take_r(&mut m, &mut pl, ta)?;
            Some((vec![t0, t1, t2, t3], [w0, w1, w2, w3, w4, w5, w6, w7, w8]))
        }
    }
}

/// Exact bitmask-pruned arrangement multiplicity counter over all `9!` permutations, capped at
/// `cap` (pass `max_mu + 1` to test `μ ≤ max_mu`).
pub fn arrangements_cap_h9(
    sched: H9Schedule,
    n_pool: usize,
    entries: &[usize; H9_GATES],
    tags: &[usize],
    cap: u32,
) -> u32 {
    if cap == 0 || tags.len() != sched.g_tags() || n_pool > 127 {
        return 0;
    }
    let full = (1u128 << n_pool) - 1;
    let mut tm = 0u128;
    for &t in tags {
        if t >= n_pool {
            return 0;
        }
        tm |= 1u128 << t;
    }
    let mut found = 0u32;

    match sched {
        H9Schedule::Tags87AsymG5 => {
            for i1 in 0..9 {
                let (mut m1, mut pl1) = (full, n_pool);
                let Some(r1) = take_e(&mut m1, &mut pl1, entries[i1]) else {
                    continue;
                };
                let w1 = r1 + 3;
                for i0 in 0..9 {
                    if i0 == i1 {
                        continue;
                    }
                    let (mut m2, mut pl2) = (m1, pl1);
                    let Some(r0) = take_e(&mut m2, &mut pl2, entries[i0]) else {
                        continue;
                    };
                    let ta = (r0 + 2).abs_diff(w1) as isize;
                    let u2 = (1u16 << i1) | (1u16 << i0);
                    let mut rem7 = [0usize; 7];
                    let mut n7 = 0;
                    for k in 0..9 {
                        if (u2 >> k) & 1 == 0 {
                            rem7[n7] = k;
                            n7 += 1;
                        }
                    }
                    for a in 0..7 {
                        let (mut m3, mut pl3) = (m2, pl2);
                        let Some(r4) = take_e(&mut m3, &mut pl3, entries[rem7[a]]) else {
                            continue;
                        };
                        let w4 = r4 + 6;
                        for b in 0..7 {
                            if b == a {
                                continue;
                            }
                            let (mut m4, mut pl4) = (m3, pl3);
                            let Some(r3) = take_e(&mut m4, &mut pl4, entries[rem7[b]]) else {
                                continue;
                            };
                            let w3 = r3 + 5;
                            let t0_idx = w3.abs_diff(w4) as isize - 2;
                            for c in 0..7 {
                                if c == a || c == b {
                                    continue;
                                }
                                let (mut m5, mut pl5, mut rt5) = (m4, pl4, tm);
                                let Some(r2) = take_e(&mut m5, &mut pl5, entries[rem7[c]]) else {
                                    continue;
                                };
                                let tb = (r2 + 4) as isize;
                                if !take_t_chk(&mut m5, &mut pl5, t0_idx, &mut rt5) {
                                    continue;
                                }
                                let mut rem4 = [0usize; 4];
                                let mut n4 = 0;
                                for (k, &rv) in rem7.iter().enumerate() {
                                    if k != a && k != b && k != c {
                                        rem4[n4] = rv;
                                        n4 += 1;
                                    }
                                }
                                for d in 0..4 {
                                    let (mut m6, mut pl6) = (m5, pl5);
                                    let Some(r7) = take_e(&mut m6, &mut pl6, entries[rem4[d]])
                                    else {
                                        continue;
                                    };
                                    let w7 = r7 + 7;
                                    for e in 0..4 {
                                        if e == d {
                                            continue;
                                        }
                                        let (mut m7, mut pl7) = (m6, pl6);
                                        let Some(r6) = take_e(&mut m7, &mut pl7, entries[rem4[e]])
                                        else {
                                            continue;
                                        };
                                        let w6 = r6 + 6;
                                        for f in 0..4 {
                                            if f == d || f == e {
                                                continue;
                                            }
                                            let last = 6 - d - e - f;
                                            let (mut m8, mut pl8, mut rt8) = (m7, pl7, rt5);
                                            let Some(r5) =
                                                take_e(&mut m8, &mut pl8, entries[rem4[f]])
                                            else {
                                                continue;
                                            };
                                            if !take_t_chk(
                                                &mut m8,
                                                &mut pl8,
                                                w7 as isize - 4,
                                                &mut rt8,
                                            ) {
                                                continue;
                                            }
                                            let tc = (r5 + 5).abs_diff(w6) as isize;
                                            if take_e(&mut m8, &mut pl8, entries[rem4[last]])
                                                .is_none()
                                            {
                                                continue;
                                            }
                                            if !take_t_chk(&mut m8, &mut pl8, tc - 2, &mut rt8) {
                                                continue;
                                            }
                                            if !take_t_chk(&mut m8, &mut pl8, tb - 1, &mut rt8) {
                                                continue;
                                            }
                                            if !take_t_chk(&mut m8, &mut pl8, ta, &mut rt8) {
                                                continue;
                                            }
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
        H9Schedule::ThreeLastPlainG5 => {
            for i1 in 0..9 {
                let (mut m1, mut pl1) = (full, n_pool);
                let Some(r1) = take_e(&mut m1, &mut pl1, entries[i1]) else {
                    continue;
                };
                let w1 = r1 + 3;
                for i0 in 0..9 {
                    if i0 == i1 {
                        continue;
                    }
                    let (mut m2, mut pl2) = (m1, pl1);
                    let Some(r0) = take_e(&mut m2, &mut pl2, entries[i0]) else {
                        continue;
                    };
                    let ta = (r0 + 2).abs_diff(w1) as isize;
                    let u2 = (1u16 << i1) | (1u16 << i0);
                    for i3 in 0..9 {
                        if (u2 >> i3) & 1 != 0 {
                            continue;
                        }
                        let (mut m3, mut pl3) = (m2, pl2);
                        let Some(r3) = take_e(&mut m3, &mut pl3, entries[i3]) else {
                            continue;
                        };
                        let w3 = r3 + 4;
                        let u3 = u2 | (1u16 << i3);
                        for i2 in 0..9 {
                            if (u3 >> i2) & 1 != 0 {
                                continue;
                            }
                            let (mut m4, mut pl4) = (m3, pl3);
                            let Some(r2) = take_e(&mut m4, &mut pl4, entries[i2]) else {
                                continue;
                            };
                            let tb = (r2 + 3).abs_diff(w3) as isize;
                            let u4 = u3 | (1u16 << i2);
                            let mut rem5 = [0usize; 5];
                            let mut n5 = 0;
                            for k in 0..9 {
                                if (u4 >> k) & 1 == 0 {
                                    rem5[n5] = k;
                                    n5 += 1;
                                }
                            }
                            for a in 0..5 {
                                let (mut m5, mut pl5) = (m4, pl4);
                                let Some(r6) = take_e(&mut m5, &mut pl5, entries[rem5[a]]) else {
                                    continue;
                                };
                                let w6 = r6 + 7;
                                for b in 0..5 {
                                    if b == a {
                                        continue;
                                    }
                                    let (mut m6, mut pl6) = (m5, pl5);
                                    let Some(r5) = take_e(&mut m6, &mut pl6, entries[rem5[b]])
                                    else {
                                        continue;
                                    };
                                    let w5 = r5 + 6;
                                    for c in 0..5 {
                                        if c == a || c == b {
                                            continue;
                                        }
                                        let (mut m7, mut pl7, mut rt7) = (m6, pl6, tm);
                                        let Some(r4) = take_e(&mut m7, &mut pl7, entries[rem5[c]])
                                        else {
                                            continue;
                                        };
                                        if !take_t_chk(&mut m7, &mut pl7, w6 as isize - 4, &mut rt7)
                                        {
                                            continue;
                                        }
                                        let tc = (r4 + 5).abs_diff(w5) as isize;
                                        let mut p2 = [0usize; 2];
                                        let mut np = 0;
                                        for (k, &rv) in rem5.iter().enumerate() {
                                            if k != a && k != b && k != c {
                                                p2[np] = rv;
                                                np += 1;
                                            }
                                        }
                                        for sw in 0..2 {
                                            let (mut m8, mut pl8, mut rt8) = (m7, pl7, rt7);
                                            let Some(r8) =
                                                take_e(&mut m8, &mut pl8, entries[p2[sw]])
                                            else {
                                                continue;
                                            };
                                            let Some(r7) =
                                                take_e(&mut m8, &mut pl8, entries[p2[1 - sw]])
                                            else {
                                                continue;
                                            };
                                            let td = (r7 + 5).abs_diff(r8 + 6) as isize;
                                            if !take_t_chk(&mut m8, &mut pl8, td - 3, &mut rt8) {
                                                continue;
                                            }
                                            if !take_t_chk(&mut m8, &mut pl8, tc - 2, &mut rt8) {
                                                continue;
                                            }
                                            if !take_t_chk(&mut m8, &mut pl8, tb - 1, &mut rt8) {
                                                continue;
                                            }
                                            if !take_t_chk(&mut m8, &mut pl8, ta, &mut rt8) {
                                                continue;
                                            }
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
        H9Schedule::P2F21P2G4 => {
            for i1 in 0..9 {
                let (mut m1, mut pl1) = (full, n_pool);
                let Some(r1) = take_e(&mut m1, &mut pl1, entries[i1]) else {
                    continue;
                };
                let w1 = r1 + 3;
                for i0 in 0..9 {
                    if i0 == i1 {
                        continue;
                    }
                    let (mut m2, mut pl2) = (m1, pl1);
                    let Some(r0) = take_e(&mut m2, &mut pl2, entries[i0]) else {
                        continue;
                    };
                    let ta = (r0 + 2).abs_diff(w1) as isize;
                    let u2 = (1u16 << i1) | (1u16 << i0);
                    let mut rem7 = [0usize; 7];
                    let mut n7 = 0;
                    for k in 0..9 {
                        if (u2 >> k) & 1 == 0 {
                            rem7[n7] = k;
                            n7 += 1;
                        }
                    }
                    for a in 0..7 {
                        let (mut m3, mut pl3) = (m2, pl2);
                        let Some(r4) = take_e(&mut m3, &mut pl3, entries[rem7[a]]) else {
                            continue;
                        };
                        let w4 = r4 + 6;
                        for b in 0..7 {
                            if b == a {
                                continue;
                            }
                            let (mut m4, mut pl4) = (m3, pl3);
                            let Some(r3) = take_e(&mut m4, &mut pl4, entries[rem7[b]]) else {
                                continue;
                            };
                            let w3 = r3 + 5;
                            for c in 0..7 {
                                if c == a || c == b {
                                    continue;
                                }
                                let (mut m5, mut pl5, mut rt5) = (m4, pl4, tm);
                                let Some(r2) = take_e(&mut m5, &mut pl5, entries[rem7[c]]) else {
                                    continue;
                                };
                                if !take_t_chk(&mut m5, &mut pl5, w4 as isize - 3, &mut rt5) {
                                    continue;
                                }
                                let tb = (r2 + 4).abs_diff(w3) as isize;
                                let mut rem4 = [0usize; 4];
                                let mut n4 = 0;
                                for (k, &rv) in rem7.iter().enumerate() {
                                    if k != a && k != b && k != c {
                                        rem4[n4] = rv;
                                        n4 += 1;
                                    }
                                }
                                for d in 0..4 {
                                    let (mut m6, mut pl6) = (m5, pl5);
                                    let Some(r6) = take_e(&mut m6, &mut pl6, entries[rem4[d]])
                                    else {
                                        continue;
                                    };
                                    let w6 = r6 + 5;
                                    for e in 0..4 {
                                        if e == d {
                                            continue;
                                        }
                                        let (mut m7, mut pl7) = (m6, pl6);
                                        let Some(r5) = take_e(&mut m7, &mut pl7, entries[rem4[e]])
                                        else {
                                            continue;
                                        };
                                        let tc = (r5 + 4).abs_diff(w6) as isize;
                                        // The remaining 2 free gates (7, 8) can be assigned in 2 orders,
                                        // BOTH producing the identical remaining pool set after removal.
                                        let mut p2 = [0usize; 2];
                                        let mut np = 0;
                                        for (k, &rv) in rem4.iter().enumerate() {
                                            if k != d && k != e {
                                                p2[np] = rv;
                                                np += 1;
                                            }
                                        }
                                        let (mut m8, mut pl8, mut rt8) = (m7, pl7, rt5);
                                        if take_e(&mut m8, &mut pl8, entries[p2[0]]).is_none() {
                                            continue;
                                        }
                                        if take_e(&mut m8, &mut pl8, entries[p2[1]]).is_none() {
                                            continue;
                                        }
                                        if !take_t_chk(&mut m8, &mut pl8, tc - 2, &mut rt8) {
                                            continue;
                                        }
                                        if !take_t_chk(&mut m8, &mut pl8, tb - 1, &mut rt8) {
                                            continue;
                                        }
                                        if !take_t_chk(&mut m8, &mut pl8, ta, &mut rt8) {
                                            continue;
                                        }
                                        // Both orderings of free gates (7, 8) are valid arrangements.
                                        found = found.saturating_add(2);
                                        if found >= cap {
                                            return cap;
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

/// Matched PQSB gate/tag solution for any `H = 9` multisig spend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct H9Solution {
    pub entries: [usize; H9_GATES],
    pub signs: [i8; H9_GATES],
    pub tags: Vec<usize>,
    pub w_nums: [usize; H9_GATES],
    pub mu: u32,
}

/// Found unsigned spend transaction + matched PQSB solution.
#[derive(Debug, Clone)]
pub struct H9SpendFound {
    pub tx: Transaction,
    pub epoch: u64,
    pub k: u64,
    pub sol: H9Solution,
}

/// Verify a candidate transaction against `hi36` targets (`N_branch` active targets inside `n_pool`),
/// requiring ZERO vault opening secrets!
#[allow(clippy::too_many_arguments)]
pub fn match_h9_tx_from_hi36(
    script: &[u8],
    code_offsets: &[usize; H9_GATES + 1],
    sched: H9Schedule,
    n_pool: usize,
    limits: [u8; H9_GATES],
    max_mu: u32,
    hi36_targets: &[u64],
    tx: &Transaction,
    input_idx: usize,
    amount: u64,
) -> Result<Option<H9Solution>, MultisigError> {
    let n_branch = hi36_targets.len();
    if n_branch == 0 || n_branch > n_pool {
        return Err(MultisigError::Setup(
            "hi36 target length out of bounds".into(),
        ));
    }
    let table = build_hi36_table(hi36_targets);
    let mut safe_rads = [(0u64, 0u64); H9_GATES];
    for (dst, &lim) in safe_rads.iter_mut().zip(&limits) {
        *dst = hi36_safe_bounds(lim)?;
    }
    let digs = bip143_digests_h9(script, code_offsets, tx, input_idx, amount)?;
    let z_hub = &digs[H9_GATES];

    let mut entries = [0usize; H9_GATES];
    let mut signs = [0i8; H9_GATES];
    let mut seen = 0u128;
    for g in 0..H9_GATES {
        let neg_d = predicate::distance(z_hub, &digs[g]).neg_mod();
        let top36 = extract_hi36_u256(&neg_d);
        let Some((ent, sgn)) = lookup_hi36_strict(&table, top36, safe_rads[g].0, safe_rads[g].1)
        else {
            return Ok(None);
        };
        if ent >= n_branch || ((seen >> ent) & 1) != 0 {
            return Ok(None);
        }
        seen |= 1u128 << ent;
        entries[g] = ent;
        signs[g] = sgn;
    }
    let Some((tags, w_nums)) = eval_h9_schedule(sched, n_pool, &entries) else {
        return Ok(None);
    };
    if tags.iter().any(|&t| t >= n_branch) {
        return Ok(None);
    }
    let mu = arrangements_cap_h9(sched, n_pool, &entries, &tags, max_mu + 1);
    if mu == 0 || mu > max_mu {
        return Ok(None);
    }
    Ok(Some(H9Solution {
        entries,
        signs,
        tags,
        w_nums,
        mu,
    }))
}

/// Verify a candidate transaction against `hi32` targets (`H4`-hardened `d >= 57` check!).
#[allow(clippy::too_many_arguments)]
pub fn match_h9_tx_from_hi32(
    script: &[u8],
    code_offsets: &[usize; H9_GATES + 1],
    sched: H9Schedule,
    n_pool: usize,
    limits: [u8; H9_GATES],
    max_mu: u32,
    hi32_targets: &[u32],
    tx: &Transaction,
    input_idx: usize,
    amount: u64,
) -> Result<Option<H9Solution>, MultisigError> {
    let n_branch = hi32_targets.len();
    if n_branch == 0 || n_branch > n_pool {
        return Err(MultisigError::Setup(
            "hi32 target length out of bounds".into(),
        ));
    }
    let table = build_hi32_table(hi32_targets);
    let mut safe_rads = [(0u32, 0u32); H9_GATES];
    for (dst, &lim) in safe_rads.iter_mut().zip(&limits) {
        *dst = hi32_safe_bounds(lim)?;
    }
    let digs = bip143_digests_h9(script, code_offsets, tx, input_idx, amount)?;
    let z_hub = &digs[H9_GATES];

    let mut entries = [0usize; H9_GATES];
    let mut signs = [0i8; H9_GATES];
    let mut seen = 0u128;
    for g in 0..H9_GATES {
        let neg_d = predicate::distance(z_hub, &digs[g]).neg_mod();
        let top32 = (neg_d.0[3] >> 32) as u32;
        let Some((ent, sgn)) = lookup_hi32_strict(&table, top32, safe_rads[g].0, safe_rads[g].1)
        else {
            return Ok(None);
        };
        if ent >= n_branch || ((seen >> ent) & 1) != 0 {
            return Ok(None);
        }
        seen |= 1u128 << ent;
        entries[g] = ent;
        signs[g] = sgn;
    }
    let Some((tags, w_nums)) = eval_h9_schedule(sched, n_pool, &entries) else {
        return Ok(None);
    };
    if tags.iter().any(|&t| t >= n_branch) {
        return Ok(None);
    }
    let mu = arrangements_cap_h9(sched, n_pool, &entries, &tags, max_mu + 1);
    if mu == 0 || mu > max_mu {
        return Ok(None);
    }
    Ok(Some(H9Solution {
        entries,
        signs,
        tags,
        w_nums,
        mu,
    }))
}

/// Multi-core SHA-NI 4-way zero-secret grinder using ONLY `hi36` targets!
///
/// Grinds full multi-output + change `SIGHASH_ALL` transactions across `nLockTime` epochs
/// with ZERO vault opening secrets.
#[allow(clippy::too_many_arguments)]
pub fn grind_h9_hi36(
    script: &[u8],
    code_offsets: &[usize; H9_GATES + 1],
    sched: H9Schedule,
    n_pool: usize,
    limits: [u8; H9_GATES],
    tight_gate: usize,
    second_gate: Option<usize>,
    max_mu: u32,
    hi36_targets: &[u64],
    base_tx: &Transaction,
    input_idx: usize,
    amount: u64,
    search_seed: &[u8; 32],
    max_epochs: u64,
    tries_per_epoch: u64,
) -> Result<H9SpendFound, MultisigError> {
    let n_branch = hi36_targets.len();
    if n_branch == 0 || n_branch > n_pool {
        return Err(MultisigError::Setup("invalid hi36 target count".into()));
    }
    if input_idx >= base_tx.input.len() {
        return Err(MultisigError::Shape("input_idx out of bounds".into()));
    }
    let table = build_hi36_table(hi36_targets);
    let mut safe_rads = [(0u64, 0u64); H9_GATES];
    for (dst, &lim) in safe_rads.iter_mut().zip(&limits) {
        *dst = hi36_safe_bounds(lim)?;
    }
    let tight_rad = safe_rads[tight_gate];
    let second_rad = second_gate.map(|sg| safe_rads[sg]);
    let chunk = 1u64 << 14; // 16,384 tries per rayon work chunk
    let n_chunks = tries_per_epoch.div_ceil(chunk);

    for epoch in 0..max_epochs {
        let mut tx_ep = base_tx.clone();
        tx_ep.input[input_idx].sequence = Sequence(stealth_epoch_sequence(search_seed, epoch)?);
        tx_ep.lock_time = LockTime::ZERO;
        let xor_mask = stealth_epoch_mask(search_seed, epoch);

        let mut fasts = Vec::with_capacity(H9_GATES + 1);
        for &off in code_offsets {
            let pre = bip143_preimage(
                &tx_ep,
                input_idx,
                &script[off..],
                amount,
                u32::from(SIGHASH_ALL),
            )?;
            fasts.push(FastPreimage4::from_bip143_preimage(&pre)?);
        }

        let stop = AtomicBool::new(false);
        let winner: Mutex<Option<(u64, u32, H9Solution)>> = Mutex::new(None);

        (0..n_chunks).into_par_iter().for_each(|ci| {
            if stop.load(Ordering::Relaxed) {
                return;
            }
            let start = ci * chunk;
            let end = (start + chunk).min(tries_per_epoch);
            let mut k = start;
            while k < end {
                if (k & 0x3ff) == 0 && stop.load(Ordering::Relaxed) {
                    return;
                }
                let mut lts = [[0u8; 4]; 4];
                let mut lt_vals = [0u32; 4];
                for lane in 0..4 {
                    let kk = (k + lane as u64).min(end - 1);
                    // Map into stealth past block-height domain `1..=400_000_000` (consensus-final).
                    let v = 1u32 + (((kk as u32) ^ xor_mask) & 0x0FFF_FFFF);
                    lt_vals[lane] = v;
                    lts[lane] = v.to_le_bytes();
                }
                let z_tight_4 = fasts[tight_gate].digest_x4(lts);
                let z_hub_4 = fasts[H9_GATES].digest_x4(lts);

                for lane in 0..4 {
                    let kk = k + lane as u64;
                    if kk >= end {
                        break;
                    }
                    let neg_t = predicate::distance(&z_hub_4[lane], &z_tight_4[lane]).neg_mod();
                    let top_t = extract_hi36_u256(&neg_t);
                    let Some((te, ts)) =
                        lookup_hi36_strict(&table, top_t, tight_rad.0, tight_rad.1)
                    else {
                        continue;
                    };
                    if te >= n_branch {
                        continue;
                    }
                    let mut entries = [0usize; H9_GATES];
                    let mut signs = [0i8; H9_GATES];
                    entries[tight_gate] = te;
                    signs[tight_gate] = ts;
                    let mut seen = 1u128 << te;

                    if let (Some(sg), Some(srad)) = (second_gate, second_rad) {
                        let zs = fasts[sg].digest_one(lts[lane]);
                        let neg_s = predicate::distance(&z_hub_4[lane], &zs).neg_mod();
                        let top_s = extract_hi36_u256(&neg_s);
                        let Some((se, ss)) = lookup_hi36_strict(&table, top_s, srad.0, srad.1)
                        else {
                            continue;
                        };
                        if se >= n_branch || ((seen >> se) & 1) != 0 {
                            continue;
                        }
                        seen |= 1u128 << se;
                        entries[sg] = se;
                        signs[sg] = ss;
                    }

                    let mut all_ok = true;
                    for g in 0..H9_GATES {
                        if g == tight_gate || Some(g) == second_gate {
                            continue;
                        }
                        let zg = fasts[g].digest_one(lts[lane]);
                        let neg_g = predicate::distance(&z_hub_4[lane], &zg).neg_mod();
                        let top_g = extract_hi36_u256(&neg_g);
                        let Some((eg, sgn)) =
                            lookup_hi36_strict(&table, top_g, safe_rads[g].0, safe_rads[g].1)
                        else {
                            all_ok = false;
                            break;
                        };
                        if eg >= n_branch || ((seen >> eg) & 1) != 0 {
                            all_ok = false;
                            break;
                        }
                        seen |= 1u128 << eg;
                        entries[g] = eg;
                        signs[g] = sgn;
                    }
                    if !all_ok {
                        continue;
                    }
                    let Some((tags, w_nums)) = eval_h9_schedule(sched, n_pool, &entries) else {
                        continue;
                    };
                    if tags.iter().any(|&t| t >= n_branch) {
                        continue;
                    }
                    let mu = arrangements_cap_h9(sched, n_pool, &entries, &tags, max_mu + 1);
                    if mu == 0 || mu > max_mu {
                        continue;
                    }
                    if let Ok(mut guard) = winner.lock() {
                        if guard.as_ref().is_none_or(|(bk, _, _)| kk < *bk) {
                            *guard = Some((
                                kk,
                                lt_vals[lane],
                                H9Solution {
                                    entries,
                                    signs,
                                    tags,
                                    w_nums,
                                    mu,
                                },
                            ));
                        }
                        stop.store(true, Ordering::Relaxed);
                    }
                    return;
                }
                k += 4;
            }
        });

        if let Some((k, lt, sol)) = winner.into_inner().ok().flatten() {
            tx_ep.lock_time = LockTime::from_consensus(lt);
            return Ok(H9SpendFound {
                tx: tx_ep,
                epoch,
                k,
                sol,
            });
        }
    }
    Err(MultisigError::Search(
        "hi36 grind exhausted epoch budget".into(),
    ))
}

/// Multi-core SHA-NI 4-way zero-secret grinder using ONLY `hi32` targets (`H4` hardened).
#[allow(clippy::too_many_arguments)]
pub fn grind_h9_hi32(
    script: &[u8],
    code_offsets: &[usize; H9_GATES + 1],
    sched: H9Schedule,
    n_pool: usize,
    limits: [u8; H9_GATES],
    tight_gate: usize,
    second_gate: Option<usize>,
    max_mu: u32,
    hi32_targets: &[u32],
    base_tx: &Transaction,
    input_idx: usize,
    amount: u64,
    search_seed: &[u8; 32],
    max_epochs: u64,
    tries_per_epoch: u64,
) -> Result<H9SpendFound, MultisigError> {
    let n_branch = hi32_targets.len();
    if n_branch == 0 || n_branch > n_pool {
        return Err(MultisigError::Setup("invalid hi32 target count".into()));
    }
    let table = build_hi32_table(hi32_targets);
    let mut safe_rads = [(0u32, 0u32); H9_GATES];
    for (dst, &lim) in safe_rads.iter_mut().zip(&limits) {
        *dst = hi32_safe_bounds(lim)?;
    }
    let tight_rad = safe_rads[tight_gate];
    let second_rad = second_gate.map(|sg| safe_rads[sg]);
    let chunk = 1u64 << 14;
    let n_chunks = tries_per_epoch.div_ceil(chunk);

    for epoch in 0..max_epochs {
        let mut tx_ep = base_tx.clone();
        tx_ep.input[input_idx].sequence = Sequence(stealth_epoch_sequence(search_seed, epoch)?);
        tx_ep.lock_time = LockTime::ZERO;
        let xor_mask = stealth_epoch_mask(search_seed, epoch);

        let mut fasts = Vec::with_capacity(H9_GATES + 1);
        for &off in code_offsets {
            let pre = bip143_preimage(
                &tx_ep,
                input_idx,
                &script[off..],
                amount,
                u32::from(SIGHASH_ALL),
            )?;
            fasts.push(FastPreimage4::from_bip143_preimage(&pre)?);
        }

        let stop = AtomicBool::new(false);
        let winner: Mutex<Option<(u64, u32, H9Solution)>> = Mutex::new(None);

        (0..n_chunks).into_par_iter().for_each(|ci| {
            if stop.load(Ordering::Relaxed) {
                return;
            }
            let start = ci * chunk;
            let end = (start + chunk).min(tries_per_epoch);
            let mut k = start;
            while k < end {
                if (k & 0x3ff) == 0 && stop.load(Ordering::Relaxed) {
                    return;
                }
                let mut lts = [[0u8; 4]; 4];
                let mut lt_vals = [0u32; 4];
                for lane in 0..4 {
                    let kk = (k + lane as u64).min(end - 1);
                    let v = 1u32 + (((kk as u32) ^ xor_mask) & 0x0FFF_FFFF);
                    lt_vals[lane] = v;
                    lts[lane] = v.to_le_bytes();
                }
                let z_tight_4 = fasts[tight_gate].digest_x4(lts);
                let z_hub_4 = fasts[H9_GATES].digest_x4(lts);

                for lane in 0..4 {
                    let kk = k + lane as u64;
                    if kk >= end {
                        break;
                    }
                    let neg_t = predicate::distance(&z_hub_4[lane], &z_tight_4[lane]).neg_mod();
                    let top_t = (neg_t.0[3] >> 32) as u32;
                    let Some((te, ts)) =
                        lookup_hi32_strict(&table, top_t, tight_rad.0, tight_rad.1)
                    else {
                        continue;
                    };
                    if te >= n_branch {
                        continue;
                    }
                    let mut entries = [0usize; H9_GATES];
                    let mut signs = [0i8; H9_GATES];
                    entries[tight_gate] = te;
                    signs[tight_gate] = ts;
                    let mut seen = 1u128 << te;

                    if let (Some(sg), Some(srad)) = (second_gate, second_rad) {
                        let zs = fasts[sg].digest_one(lts[lane]);
                        let neg_s = predicate::distance(&z_hub_4[lane], &zs).neg_mod();
                        let top_s = (neg_s.0[3] >> 32) as u32;
                        let Some((se, ss)) = lookup_hi32_strict(&table, top_s, srad.0, srad.1)
                        else {
                            continue;
                        };
                        if se >= n_branch || ((seen >> se) & 1) != 0 {
                            continue;
                        }
                        seen |= 1u128 << se;
                        entries[sg] = se;
                        signs[sg] = ss;
                    }

                    let mut all_ok = true;
                    for g in 0..H9_GATES {
                        if g == tight_gate || Some(g) == second_gate {
                            continue;
                        }
                        let zg = fasts[g].digest_one(lts[lane]);
                        let neg_g = predicate::distance(&z_hub_4[lane], &zg).neg_mod();
                        let top_g = (neg_g.0[3] >> 32) as u32;
                        let Some((eg, sgn)) =
                            lookup_hi32_strict(&table, top_g, safe_rads[g].0, safe_rads[g].1)
                        else {
                            all_ok = false;
                            break;
                        };
                        if eg >= n_branch || ((seen >> eg) & 1) != 0 {
                            all_ok = false;
                            break;
                        }
                        seen |= 1u128 << eg;
                        entries[g] = eg;
                        signs[g] = sgn;
                    }
                    if !all_ok {
                        continue;
                    }
                    let Some((tags, w_nums)) = eval_h9_schedule(sched, n_pool, &entries) else {
                        continue;
                    };
                    if tags.iter().any(|&t| t >= n_branch) {
                        continue;
                    }
                    let mu = arrangements_cap_h9(sched, n_pool, &entries, &tags, max_mu + 1);
                    if mu == 0 || mu > max_mu {
                        continue;
                    }
                    if let Ok(mut guard) = winner.lock() {
                        if guard.as_ref().is_none_or(|(bk, _, _)| kk < *bk) {
                            *guard = Some((
                                kk,
                                lt_vals[lane],
                                H9Solution {
                                    entries,
                                    signs,
                                    tags,
                                    w_nums,
                                    mu,
                                },
                            ));
                        }
                        stop.store(true, Ordering::Relaxed);
                    }
                    return;
                }
                k += 4;
            }
        });

        if let Some((k, lt, sol)) = winner.into_inner().ok().flatten() {
            tx_ep.lock_time = LockTime::from_consensus(lt);
            return Ok(H9SpendFound {
                tx: tx_ep,
                epoch,
                k,
                sol,
            });
        }
    }
    Err(MultisigError::Search(
        "hi32 grind exhausted epoch budget".into(),
    ))
}

/// Multi-core exact full-scalar grinder (used for Cold `d=59/60` tests or full-scalar search).
#[allow(clippy::too_many_arguments)]
pub fn grind_h9_scalars(
    script: &[u8],
    code_offsets: &[usize; H9_GATES + 1],
    sched: H9Schedule,
    n_pool: usize,
    limits: [u8; H9_GATES],
    tight_gate: usize,
    max_mu: u32,
    scalars: &[U256],
    base_tx: &Transaction,
    input_idx: usize,
    amount: u64,
    search_seed: &[u8; 32],
    max_epochs: u64,
    tries_per_epoch: u64,
) -> Result<H9SpendFound, MultisigError> {
    let n_branch = scalars.len();
    let table = Zeroizing::new(signed_table(scalars));
    let mut bnds = [(U256::ZERO, U256::ZERO); H9_GATES];
    for (dst, &lim) in bnds.iter_mut().zip(&limits) {
        *dst = bounds(lim)?;
    }
    let chunk = 1u64 << 14;
    let n_chunks = tries_per_epoch.div_ceil(chunk);

    for epoch in 0..max_epochs {
        let mut tx_ep = base_tx.clone();
        tx_ep.input[input_idx].sequence = Sequence(stealth_epoch_sequence(search_seed, epoch)?);
        tx_ep.lock_time = LockTime::ZERO;
        let xor_mask = stealth_epoch_mask(search_seed, epoch);

        let mut fasts = Vec::with_capacity(H9_GATES + 1);
        for &off in code_offsets {
            let pre = bip143_preimage(
                &tx_ep,
                input_idx,
                &script[off..],
                amount,
                u32::from(SIGHASH_ALL),
            )?;
            fasts.push(FastPreimage4::from_bip143_preimage(&pre)?);
        }

        let stop = AtomicBool::new(false);
        let winner: Mutex<Option<(u64, u32, H9Solution)>> = Mutex::new(None);

        (0..n_chunks).into_par_iter().for_each(|ci| {
            if stop.load(Ordering::Relaxed) {
                return;
            }
            let start = ci * chunk;
            let end = (start + chunk).min(tries_per_epoch);
            let mut k = start;
            while k < end {
                if (k & 0x3ff) == 0 && stop.load(Ordering::Relaxed) {
                    return;
                }
                let mut lts = [[0u8; 4]; 4];
                let mut lt_vals = [0u32; 4];
                for lane in 0..4 {
                    let kk = (k + lane as u64).min(end - 1);
                    let v = 1u32 + (((kk as u32) ^ xor_mask) & 0x0FFF_FFFF);
                    lt_vals[lane] = v;
                    lts[lane] = v.to_le_bytes();
                }
                let z_tight_4 = fasts[tight_gate].digest_x4(lts);
                let z_hub_4 = fasts[H9_GATES].digest_x4(lts);

                for lane in 0..4 {
                    let kk = k + lane as u64;
                    if kk >= end {
                        break;
                    }
                    let mut entries = [0usize; H9_GATES];
                    let mut signs = [0i8; H9_GATES];
                    let mut seen = 0u128;

                    let d_t = predicate::distance(&z_hub_4[lane], &z_tight_4[lane]);
                    let Some(tid) = lookup(&table, &d_t, &bnds[tight_gate].0, &bnds[tight_gate].1)
                    else {
                        continue;
                    };
                    let (te, ts) = id_parts(tid);
                    if te >= n_branch {
                        continue;
                    }
                    seen |= 1u128 << te;
                    entries[tight_gate] = te;
                    signs[tight_gate] = ts;

                    let mut ok = true;
                    for g in 0..H9_GATES {
                        if g == tight_gate {
                            continue;
                        }
                        let zg = fasts[g].digest_one(lts[lane]);
                        let hit = if limits[g] <= 59 {
                            let dg = predicate::distance(&z_hub_4[lane], &zg);
                            lookup(&table, &dg, &bnds[g].0, &bnds[g].1).and_then(|id| {
                                let (ent, sgn) = id_parts(id);
                                (ent < n_branch && ((seen >> ent) & 1) == 0).then_some((ent, sgn))
                            })
                        } else {
                            let mut found_hit = None;
                            let start_i = ((kk as usize).wrapping_mul(17) + g * 11) % n_branch;
                            for off in 0..n_branch {
                                let ent = (start_i + off) % n_branch;
                                if ((seen >> ent) & 1) != 0 {
                                    continue;
                                }
                                if let Ok(sgn) = predicate::sign_of(
                                    &z_hub_4[lane],
                                    &zg,
                                    &scalars[ent],
                                    limits[g],
                                ) {
                                    if sgn != 0 {
                                        found_hit = Some((ent, sgn));
                                        break;
                                    }
                                }
                            }
                            found_hit
                        };
                        let Some((eg, sg_i)) = hit else {
                            ok = false;
                            break;
                        };
                        seen |= 1u128 << eg;
                        entries[g] = eg;
                        signs[g] = sg_i;
                    }
                    if !ok {
                        continue;
                    }
                    let Some((tags, w_nums)) = eval_h9_schedule(sched, n_pool, &entries) else {
                        continue;
                    };
                    if tags.iter().any(|&t| t >= n_branch) {
                        continue;
                    }
                    let mu = arrangements_cap_h9(sched, n_pool, &entries, &tags, max_mu + 1);
                    if mu == 0 || mu > max_mu {
                        continue;
                    }
                    if let Ok(mut guard) = winner.lock() {
                        if guard.as_ref().is_none_or(|(bk, _, _)| kk < *bk) {
                            *guard = Some((
                                kk,
                                lt_vals[lane],
                                H9Solution {
                                    entries,
                                    signs,
                                    tags,
                                    w_nums,
                                    mu,
                                },
                            ));
                        }
                        stop.store(true, Ordering::Relaxed);
                    }
                    return;
                }
                k += 4;
            }
        });

        if let Some((k, lt, sol)) = winner.into_inner().ok().flatten() {
            tx_ep.lock_time = LockTime::from_consensus(lt);
            return Ok(H9SpendFound {
                tx: tx_ep,
                epoch,
                k,
                sol,
            });
        }
    }
    Err(MultisigError::Search(
        "scalar grind exhausted epoch budget".into(),
    ))
}

// ================================================================================================
// Shared Witness Assembly & `Flags::STANDARD` Verification
// ================================================================================================

/// Assemble and verify a P2WSH witness for any `H = 9` multisig spend (`Leading` or `HubPostEndif`).
///
/// Notice `tag_hashes` are the `g` pre-computed `32 B` `Tag_t = SHA256(DER(R, s_t, 0x01))` values
/// (so deferred-tag scalars NEVER need to be reconstructed or disclosed!).
#[allow(clippy::too_many_arguments)]
pub fn assemble_h9_witness(
    script: &[u8],
    code_offsets: &[usize; H9_GATES + 1],
    sched: H9Schedule,
    placement: HeaderPlacement,
    n_pool: usize,
    limits: [u8; H9_GATES],
    max_mu: u32,
    branch_coms: &[[u8; 32]],
    tx: &Transaction,
    input_idx: usize,
    funding_amount: u64,
    sol: &H9Solution,
    gate_scalars: &[U256; H9_GATES],
    tag_hashes: &[[u8; 32]],
    quorum_der_sigs: &[Vec<u8>],
    branch_selector: Option<bool>,
) -> Result<Transaction, MultisigError> {
    let g_tags = sched.g_tags();
    if tag_hashes.len() != g_tags || sol.tags.len() != g_tags {
        return Err(MultisigError::Shape(format!(
            "expected {g_tags} deferred tags, got {} / {}",
            tag_hashes.len(),
            sol.tags.len()
        )));
    }
    // Verify distinct indices within `branch_coms`.
    let n_branch = branch_coms.len();
    let mut seen = HashSet::with_capacity(H9_GATES + g_tags);
    for (g, &e) in sol.entries.iter().enumerate() {
        if e >= n_branch || !seen.insert(e) {
            return Err(MultisigError::Solution(format!(
                "gate {g} entry {e} invalid or duplicate"
            )));
        }
    }
    for (j, &t) in sol.tags.iter().enumerate() {
        if t >= n_branch || !seen.insert(t) {
            return Err(MultisigError::Solution(format!(
                "tag {j} index {t} invalid or duplicate"
            )));
        }
    }
    let (exp_tags, exp_w) = eval_h9_schedule(sched, n_pool, &sol.entries)
        .ok_or_else(|| MultisigError::Solution("H9 schedule evaluation failed".into()))?;
    if exp_tags != sol.tags || exp_w != sol.w_nums {
        return Err(MultisigError::Solution(
            "solution tags or pick numbers mismatch schedule".into(),
        ));
    }
    let mu = arrangements_cap_h9(sched, n_pool, &sol.entries, &sol.tags, max_mu + 1);
    if mu == 0 || mu > max_mu {
        return Err(MultisigError::Solution(format!(
            "arrangement multiplicity mu={mu} exceeds max_mu={max_mu}"
        )));
    }

    let digs = bip143_digests_h9(script, code_offsets, tx, input_idx, funding_amount)?;
    let z_hub = &digs[H9_GATES];

    let mut sigmas: Vec<Zeroizing<Vec<u8>>> = Vec::with_capacity(H9_GATES);
    let mut ts: Vec<Vec<u8>> = Vec::with_capacity(H9_GATES);
    let mut as_keys: Vec<[u8; 33]> = Vec::with_capacity(H9_GATES);
    let mut bs_keys: Vec<[u8; 33]> = Vec::with_capacity(H9_GATES);

    for (g, &z_gate) in digs.iter().take(H9_GATES).enumerate() {
        let s = &gate_scalars[g];
        let mut sigma_buf = Zeroizing::new([0u8; ec::DER_MAX]);
        let sigma_len = ec::der_into(&PQSB_R, s, SIGHASH_ALL, &mut sigma_buf);
        let sigma_slice = &sigma_buf[..sigma_len];
        if hash256_bytes(sigma_slice) != branch_coms[sol.entries[g]] {
            return Err(MultisigError::Solution(format!(
                "gate {g}: reconstructed scalar does not match commitment {}",
                sol.entries[g]
            )));
        }
        let (t_sig, a_pk, b_pk) = predicate::items(z_hub, &z_gate, s, sol.signs[g])?
            .ok_or_else(|| MultisigError::Solution("predicate key hit point at infinity".into()))?;
        if t_sig.len() != usize::from(limits[g]) {
            return Err(MultisigError::Solution(format!(
                "gate {g}: |T|={} != expected {}",
                t_sig.len(),
                limits[g]
            )));
        }
        sigmas.push(Zeroizing::new(sigma_slice.to_vec()));
        ts.push(t_sig);
        as_keys.push(a_pk);
        bs_keys.push(b_pk);
    }

    for (j, (&t_idx, tag_h)) in sol.tags.iter().zip(tag_hashes.iter()).enumerate() {
        if sha256_bytes(tag_h) != branch_coms[t_idx] {
            return Err(MultisigError::Solution(format!(
                "tag {j}: SHA256(tag) does not match commitment {t_idx}"
            )));
        }
    }

    let mut w = Witness::new();

    // For Hub-CMSV (`ImmSS-2of3`), the 2-of-3 `[dummy, sig_0, sig_1]` sit at the very bottom of
    // the witness stack so Hub executes `OP_2 <pks> OP_3 CMSV` cleanly after `OP_15 CMSV + 3× CSV`.
    if placement == HeaderPlacement::HubPostEndif {
        w.push([]);
        for sig in quorum_der_sigs {
            w.push(sig);
        }
    }

    for i in [8usize, 7, 6] {
        w.push(&*sigmas[i]);
        w.push(bs_keys[i]);
    }
    w.push([]); // Hub OP_15 CMSV BIP-147 NULLDUMMY
    for i in (0..6).rev() {
        w.push(&*sigmas[i]);
    }
    for t in &ts {
        w.push(t);
    }
    w.push(encode_num(15));
    for i in (0..6).rev() {
        w.push(bs_keys[i]);
    }
    for a in &as_keys[..4] {
        w.push(a);
    }
    for tag_h in tag_hashes.iter().rev() {
        w.push(tag_h);
    }
    for a in &as_keys[4..9] {
        w.push(a);
    }
    for i in (0..H9_GATES).rev() {
        w.push(encode_num(sol.w_nums[i] as i64));
    }

    match (placement, branch_selector) {
        (HeaderPlacement::HubPostEndif, Some(sel)) => {
            if sel {
                w.push([0x01]);
            } else {
                w.push([]);
            }
        }
        (HeaderPlacement::Leading, None) => {
            w.push([]); // Leading m-of-n CMSV BIP-147 NULLDUMMY
            for sig in quorum_der_sigs {
                w.push(sig);
            }
        }
        _ => {
            return Err(MultisigError::Shape(
                "mismatched HeaderPlacement and branch_selector".into(),
            ));
        }
    }

    w.push(script);

    let stack_items = w.len().saturating_sub(1);
    if stack_items > MAX_STANDARD_P2WSH_ITEMS {
        return Err(MultisigError::Gate(format!(
            "witness stack items {stack_items} exceeds {MAX_STANDARD_P2WSH_ITEMS}"
        )));
    }
    for item in w.iter().take(stack_items) {
        if item.len() > MAX_STANDARD_P2WSH_ITEM {
            return Err(MultisigError::Gate(format!(
                "witness item {} B exceeds {MAX_STANDARD_P2WSH_ITEM} B standard limit",
                item.len()
            )));
        }
    }

    let mut signed = tx.clone();
    signed.input[input_idx].witness = w;

    let spk = p2wsh_script_pubkey(script);
    verify_input(&signed, input_idx, &spk, funding_amount, Flags::STANDARD)
        .map_err(|e| MultisigError::Gate(format!("{e:?}")))?;
    Ok(signed)
}
