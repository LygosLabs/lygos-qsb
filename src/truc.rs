//! BIP-431 `TRUC v3` (`nVersion = 3`) + BIP-433 `P2A` (`OP_1 <0x4e73>`) CPFP confirmation
//! insurance helpers for PQSB vault spends.
//!
//! # Why CPFP via `TRUC v3 + 240-sat P2A` is required
//!
//! A broadcast PQSB spend is cryptographically one-shot immutable: broadcasting a second RBF
//! replacement reveals a second 9-opening / tag set, collapsing `mu` by `~21+` bits, while
//! re-grinding over the exact same 9 openings has forgery difficulty `2^79`–`2^87`. Attaching a
//! 13-byte `240`-sat `P2A` anchor output on a `TRUC v3` (`nVersion = 3`) parent allows any
//! keyless watchtower to CPFP-bump the parent inside a `<= 1,000 vB` TRUC child with sibling
//! eviction and zero access to vault keys.
//!
//! # Core 28.0 vs Core 29.0 ephemeral-dust policy
//!
//! - `240`-sat `P2A` + non-zero parent fee relays **solo AND in 1P1C packages** on both Bitcoin
//!   Core 28.0+ and 29.0+ (`GetDustThreshold` at 3 sat/vB = `(13 + 67) * 3 = 240` sats).
//! - `0`-sat `P2A` + non-zero parent fee is **REJECTED** on both Core 28.0 (`dust`) and Core 29.0
//!   (`PreCheckEphemeralTx`: a tx with an ephemeral dust output MUST have `0`-sat fee).
//! - `0`-sat `P2A` + `0`-sat parent fee is only valid inside a Core 29.0+ 1P1C package whose
//!   TRUC child spends the `P2A` output with an empty witness and pays the full package fee.
//!
//! # Strict `SIGHASH_ALL` (`0x01`) requirement
//!
//! Confirmation insurance MUST strictly use `SIGHASH_ALL (0x01)` and NEVER
//! `SIGHASH_ALL | ANYONECANPAY (0x81)`: under `0x81`, an attacker with a CRQC can splice an extra
//! input and malleate `parent_txid`, breaking every child transaction referencing it.

use bitcoin::absolute::LockTime;
use bitcoin::hashes::{hash160, Hash};
use bitcoin::transaction::Version;
use bitcoin::{Amount, OutPoint, Script, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Witness};

use crate::ec;
use crate::spend::{nonce_script, Funding, SpendMode, MAX_MONEY, NONCE_LEN};
use crate::tags_h256::{TagsH256Lock, TagsH256Public, TagsH256Solution};
use crate::tx::{bip143_digest, SIGHASH_ALL, SIGHASH_ALL_ANYONECANPAY};
use crate::u256::U256;
use crate::QsbError;

/// Exact BIP-433 Pay-to-Anchor (`P2A`) `scriptPubKey` bytes: `OP_1 <0x4e73>` (`bc1pfeessrawgf`).
pub const P2A_BYTES: [u8; 4] = [0x51, 0x02, 0x4e, 0x73];

/// Bitcoin Core 28.0/29.0 `P2A` non-ephemeral dust threshold at 3 sat/vB: `(13 + 67) * 3 = 240` sats.
pub const P2A_DUST_SATS: u64 = 240;

/// BIP-431 TRUC transaction version (`nVersion = 3`).
pub const TRUC_VERSION: Version = Version(3);

/// BIP-431 maximum TRUC v3 parent virtual size (`10,000 vB` / `40,000 WU`).
pub const TRUC_PARENT_MAX_VSIZE: usize = 10_000;

/// BIP-431 maximum TRUC v3 child virtual size (`1,000 vB` / `4,000 WU`).
pub const TRUC_CHILD_MAX_VSIZE: usize = 1_000;

/// Bitcoin Core relay policy rule-set checked by [`check_truc_package`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TrucPolicy {
    /// Bitcoin Core 28.0 (BIP-431 TRUC + BIP-433 P2A; no ephemeral dust -> `P2A >= 240` sats).
    Core28,
    /// Bitcoin Core 29.0+ (adds ephemeral dust: `0`-sat P2A allowed ONLY with `0`-sat parent fee
    /// inside a 1P1C package whose child spends the P2A output).
    Core29,
}

/// Returns `true` if `spk` is the exact BIP-433 `P2A` scriptPubKey (`OP_1 <0x4e73>`).
pub fn is_p2a(spk: &Script) -> bool {
    spk.as_bytes() == P2A_BYTES
}

/// Build the BIP-433 `P2A` `scriptPubKey` (`OP_1 <0x4e73>` = `[0x51, 0x02, 0x4e, 0x73]`).
pub fn p2a_script_pubkey() -> ScriptBuf {
    ScriptBuf::from_bytes(P2A_BYTES.to_vec())
}

/// Build a `P2A` `TxOut` carrying `sats` satoshis.
pub fn p2a_txout(sats: u64) -> TxOut {
    TxOut {
        value: Amount::from_sat(sats),
        script_pubkey: p2a_script_pubkey(),
    }
}

/// Build the recommended solo-relayable `240`-sat `P2A` anchor `TxOut` (`P2A_DUST_SATS`).
pub fn p2a_anchor_txout() -> TxOut {
    p2a_txout(P2A_DUST_SATS)
}

/// Standard P2WPKH `scriptPubKey` (`OP_0 <20-byte HASH160(pk)>`) for a fee-sponsor compressed key.
pub fn p2wpkh_script_pubkey(pubkey: &[u8; 33]) -> ScriptBuf {
    let h = hash160::Hash::hash(pubkey).to_byte_array();
    let mut spk = Vec::with_capacity(22);
    spk.push(0x00);
    spk.push(0x14);
    spk.extend_from_slice(&h);
    ScriptBuf::from_bytes(spk)
}

/// BIP-143 P2WPKH `scriptCode` (`OP_DUP OP_HASH160 <20-byte HASH160(pk)> OP_EQUALVERIFY OP_CHECKSIG`).
pub fn p2wpkh_script_code(pubkey: &[u8; 33]) -> Vec<u8> {
    let h = hash160::Hash::hash(pubkey).to_byte_array();
    let mut sc = Vec::with_capacity(25);
    sc.extend_from_slice(&[0x76, 0xa9, 0x14]);
    sc.extend_from_slice(&h);
    sc.extend_from_slice(&[0x88, 0xac]);
    sc
}

/// Enforce that a TRUC v3 + P2A spend uses strictly `SIGHASH_ALL (0x01)`. Explicitly refuses
/// `SIGHASH_ALL | ANYONECANPAY (0x81)` (and any other sighash type) because `0x81` permits
/// input-splicing txid malleation of the parent transaction.
pub fn check_truc_sighash(sighash_type: u8) -> Result<(), QsbError> {
    if sighash_type == SIGHASH_ALL_ANYONECANPAY {
        return Err(QsbError::Shape(
            "TRUC v3 + P2A confirmation insurance strictly forbids SIGHASH_ALL|ANYONECANPAY (0x81): \
             input splicing malleates parent_txid; use SIGHASH_ALL (0x01)"
                .into(),
        ));
    }
    if sighash_type != SIGHASH_ALL {
        return Err(QsbError::Shape(format!(
            "TRUC v3 + P2A requires strictly SIGHASH_ALL (0x01), got 0x{sighash_type:02x}"
        )));
    }
    Ok(())
}

/// Build the output list for a `TRUC v3 + P2A` PQSB parent transaction: caller payment outputs,
/// followed by a `p2a_sats` `P2A` anchor output (recommended `P2A_DUST_SATS = 240`), and an
/// optional trailing 0-sat 34-byte `OP_RETURN <32 B>` salt/nonce output.
///
/// Returns `(outputs, p2a_vout)`. Refuses empty payments, duplicate P2A outputs, or outputs
/// exceeding `MAX_MONEY`.
pub fn parent_outputs(
    mut payments: Vec<TxOut>,
    p2a_sats: u64,
    op_return_salt: Option<[u8; NONCE_LEN]>,
) -> Result<(Vec<TxOut>, u32), QsbError> {
    if payments.is_empty() {
        return Err(QsbError::Shape(
            "TRUC parent must carry at least one payment output".into(),
        ));
    }
    if payments.iter().any(|o| is_p2a(&o.script_pubkey)) {
        return Err(QsbError::Shape(
            "payments already contain a P2A anchor output".into(),
        ));
    }
    if payments.iter().any(|o| o.script_pubkey.is_op_return()) {
        return Err(QsbError::Shape(
            "payments must not include an OP_RETURN output".into(),
        ));
    }
    let p2a_vout = u32::try_from(payments.len())
        .map_err(|_| QsbError::Shape("too many payment outputs".into()))?;
    payments.push(p2a_txout(p2a_sats));
    if let Some(salt) = op_return_salt {
        payments.push(TxOut {
            value: Amount::ZERO,
            script_pubkey: nonce_script(&salt),
        });
    }
    let total = payments
        .iter()
        .try_fold(0u64, |acc, o| acc.checked_add(o.value.to_sat()))
        .ok_or_else(|| QsbError::Shape("parent outputs overflow u64".into()))?;
    if total > MAX_MONEY {
        return Err(QsbError::Shape("parent outputs exceed MAX_MONEY".into()));
    }
    Ok((payments, p2a_vout))
}

/// Build an unsigned `TRUC v3` (`nVersion = 3`) single-input parent transaction paying `payments`,
/// a `p2a_sats` `P2A` anchor output (default `P2A_DUST_SATS = 240`), and an optional trailing
/// 34-byte `OP_RETURN <32 B>` salt output for `TwoLevel` / `Fresh` grinding.
///
/// Enforces `check_truc_sighash(sighash_type)` (`SIGHASH_ALL = 0x01` only) and checks that total
/// outputs do not exceed `funding.amount()`. Returns `(tx, p2a_vout)`.
pub fn build_truc_parent_tx(
    funding: &Funding,
    payments: Vec<TxOut>,
    p2a_sats: u64,
    op_return_salt: Option<[u8; NONCE_LEN]>,
    sighash_type: u8,
) -> Result<(Transaction, u32), QsbError> {
    check_truc_sighash(sighash_type)?;
    let (output, p2a_vout) = parent_outputs(payments, p2a_sats, op_return_salt)?;
    let total: u64 = output.iter().map(|o| o.value.to_sat()).sum();
    if total > funding.amount() {
        return Err(QsbError::Shape(
            "TRUC parent outputs exceed funding value".into(),
        ));
    }
    let tx = Transaction {
        version: TRUC_VERSION,
        lock_time: LockTime::ZERO,
        input: vec![TxIn {
            previous_output: funding.outpoint(),
            script_sig: ScriptBuf::new(),
            sequence: Sequence::MAX,
            witness: Witness::new(),
        }],
        output,
    };
    Ok((tx, p2a_vout))
}

/// Locate the unique `P2A` output index in `parent`, returning an error if missing or duplicated.
pub fn find_p2a_vout(parent: &Transaction) -> Result<u32, QsbError> {
    let mut found = None;
    for (idx, out) in parent.output.iter().enumerate() {
        if is_p2a(&out.script_pubkey) {
            if found.is_some() {
                return Err(QsbError::Shape(
                    "TRUC parent contains multiple P2A outputs".into(),
                ));
            }
            found =
                Some(u32::try_from(idx).map_err(|_| QsbError::Shape("P2A vout overflow".into()))?);
        }
    }
    found.ok_or_else(|| QsbError::Shape("TRUC parent has no P2A anchor output".into()))
}

/// Check TRUC v3 parent constraints: `nVersion == 3`, `vsize <= 10,000 vB`, strictly
/// `SIGHASH_ALL (0x01)` (explicitly rejecting `0x81`), valid funding conservation, and a unique
/// `P2A` output (enforcing `>= 240` sats when `require_solo_p2a` is true).
///
/// Returns `(p2a_vout, parent_fee_sats)`.
pub fn check_truc_parent(
    parent: &Transaction,
    parent_in_sats: u64,
    sighash_type: u8,
    require_solo_p2a: bool,
) -> Result<(u32, u64), QsbError> {
    check_truc_sighash(sighash_type)?;
    if parent.version != TRUC_VERSION {
        return Err(QsbError::Shape(format!(
            "TRUC parent must have nVersion = 3, got {}",
            parent.version.0
        )));
    }
    let parent_vb = parent.vsize();
    if parent_vb > TRUC_PARENT_MAX_VSIZE {
        return Err(QsbError::Shape(format!(
            "TRUC parent vsize {parent_vb} vB exceeds BIP-431 cap {TRUC_PARENT_MAX_VSIZE} vB"
        )));
    }
    let out_sats = parent
        .output
        .iter()
        .try_fold(0u64, |acc, o| acc.checked_add(o.value.to_sat()))
        .ok_or_else(|| QsbError::Shape("TRUC parent outputs overflow".into()))?;
    if out_sats > MAX_MONEY {
        return Err(QsbError::Shape(
            "TRUC parent outputs exceed MAX_MONEY".into(),
        ));
    }
    let parent_fee = parent_in_sats
        .checked_sub(out_sats)
        .ok_or_else(|| QsbError::Shape("TRUC parent outputs exceed funding value".into()))?;
    let p2a_vout = find_p2a_vout(parent)?;
    let p2a_sats = parent
        .output
        .get(p2a_vout as usize)
        .map_or(0, |o| o.value.to_sat());
    if require_solo_p2a && p2a_sats < P2A_DUST_SATS {
        return Err(QsbError::Shape(format!(
            "solo-relayable P2A requires >= {P2A_DUST_SATS} sats, got {p2a_sats} sats"
        )));
    }
    Ok((p2a_vout, parent_fee))
}

/// Audit Bitcoin Core 28.0 / 29.0 TRUC v3 + P2A solo or 1P1C package policy (including Core 29.0
/// `PreCheckEphemeralTx` and `CheckEphemeralSpends`, `<= 10,000 vB` parent, `<= 1,000 vB` child,
/// empty P2A witness, and `>= 1 sat/vB` package feerate).
pub fn check_truc_package(
    policy: TrucPolicy,
    parent: &Transaction,
    parent_in_sats: u64,
    sighash_type: u8,
    child: Option<(&Transaction, u64)>,
) -> Result<(), QsbError> {
    let (_, parent_fee) = check_truc_parent(parent, parent_in_sats, sighash_type, false)?;
    let parent_vb = parent.vsize();

    let mut dust_vouts = Vec::new();
    for (vout, out) in parent.output.iter().enumerate() {
        if out.script_pubkey.is_op_return() {
            continue;
        }
        let dust_thresh = if is_p2a(&out.script_pubkey) {
            P2A_DUST_SATS
        } else if out.script_pubkey.is_p2wpkh() {
            294
        } else {
            330
        };
        if out.value.to_sat() < dust_thresh {
            let v = u32::try_from(vout).unwrap_or(u32::MAX);
            dust_vouts.push((v, out.value.to_sat(), dust_thresh));
        }
    }

    if let Some(&(dust_vout, dust_val, dust_thresh)) = dust_vouts.first() {
        match policy {
            TrucPolicy::Core28 => {
                return Err(QsbError::Shape(format!(
                    "Core 28.0 rejects dust output vout={dust_vout} ({dust_val} < {dust_thresh} sats; \
                     use >= {P2A_DUST_SATS} sats for P2A)"
                )));
            }
            TrucPolicy::Core29 => {
                if parent_fee != 0 {
                    return Err(QsbError::Shape(format!(
                        "Core 29.0 PreCheckEphemeralTx: tx with dust output vout={dust_vout} \
                         must have 0-sat fee (got {parent_fee} sats)"
                    )));
                }
                if dust_vouts.len() > 1 {
                    return Err(QsbError::Shape(
                        "Core 29.0 allows at most 1 ephemeral dust output per parent".into(),
                    ));
                }
                let Some((c_tx, _)) = child else {
                    return Err(QsbError::Shape(
                        "Core 29.0 CheckEphemeralSpends: 0-fee ephemeral dust parent cannot relay solo; \
                         requires a 1P1C TRUC child spending the P2A output"
                            .into(),
                    ));
                };
                let p_txid = parent.compute_txid();
                let spent = c_tx.input.iter().any(|i| {
                    i.previous_output
                        == OutPoint {
                            txid: p_txid,
                            vout: dust_vout,
                        }
                });
                if !spent {
                    return Err(QsbError::Shape(
                        "Core 29.0 CheckEphemeralSpends: child does not spend ephemeral P2A output"
                            .into(),
                    ));
                }
            }
        }
    }

    if let Some((c_tx, sponsor_in_sats)) = child {
        check_truc_child(parent, parent_vb, parent_fee, c_tx, sponsor_in_sats)?;
    }

    Ok(())
}

fn check_truc_child(
    parent: &Transaction,
    parent_vb: usize,
    parent_fee: u64,
    c_tx: &Transaction,
    sponsor_in_sats: u64,
) -> Result<(), QsbError> {
    if c_tx.version != TRUC_VERSION {
        return Err(QsbError::Shape(format!(
            "TRUC child must have nVersion = 3, got {}",
            c_tx.version.0
        )));
    }
    let child_vb = c_tx.vsize();
    if child_vb > TRUC_CHILD_MAX_VSIZE {
        return Err(QsbError::Shape(format!(
            "TRUC child vsize {child_vb} vB exceeds BIP-431 cap {TRUC_CHILD_MAX_VSIZE} vB"
        )));
    }
    let p_txid = parent.compute_txid();
    let mut child_in_sats = sponsor_in_sats;
    let mut spent_parent = false;
    for inp in &c_tx.input {
        if inp.previous_output.txid == p_txid {
            spent_parent = true;
            let p_out = parent
                .output
                .get(inp.previous_output.vout as usize)
                .ok_or_else(|| QsbError::Shape("child references missing parent vout".into()))?;
            if is_p2a(&p_out.script_pubkey) && !inp.witness.is_empty() {
                return Err(QsbError::Shape(
                    "BIP-433 P2A input must carry an empty witness stack".into(),
                ));
            }
            child_in_sats = child_in_sats
                .checked_add(p_out.value.to_sat())
                .ok_or_else(|| QsbError::Shape("child input value overflow".into()))?;
        }
    }
    if !spent_parent {
        return Err(QsbError::Shape(
            "TRUC child does not spend an output of the parent transaction".into(),
        ));
    }
    let child_out_sats = c_tx
        .output
        .iter()
        .try_fold(0u64, |acc, o| acc.checked_add(o.value.to_sat()))
        .ok_or_else(|| QsbError::Shape("child output value overflow".into()))?;
    let child_fee = child_in_sats
        .checked_sub(child_out_sats)
        .ok_or_else(|| QsbError::Shape("TRUC child outputs exceed inputs".into()))?;
    let pkg_vb = u64::try_from(parent_vb.saturating_add(child_vb)).unwrap_or(u64::MAX);
    let pkg_fee = parent_fee.saturating_add(child_fee);
    if pkg_fee < pkg_vb {
        return Err(QsbError::Shape(format!(
            "TRUC package feerate below 1 sat/vB ({pkg_fee} sats / {pkg_vb} vB)"
        )));
    }
    Ok(())
}

/// Fee-sponsor P2WPKH input descriptor for building a keyless Watchtower CPFP child via
/// [`build_cpfp_child`].
#[derive(Debug, Clone)]
pub struct CpfpSponsor {
    /// Outpoint of the fee-sponsor P2WPKH UTXO.
    pub outpoint: OutPoint,
    /// Value of the fee-sponsor UTXO in satoshis.
    pub amount: u64,
    /// Compressed secp256k1 pubkey (`0x02`/`0x03 || 32 B`) of the fee-sponsor UTXO.
    pub pubkey: [u8; 33],
    /// Change `scriptPubKey` receiving `sponsor.amount + p2a_sats - child_fee`.
    pub change_spk: ScriptBuf,
}

/// Result of [`build_cpfp_child`].
#[derive(Debug, Clone)]
pub struct CpfpChild {
    /// Signed `TRUC v3` (`<= 1,000 vB`) CPFP child transaction (input 0 = P2A empty witness,
    /// input 1 = signed P2WPKH fee sponsor).
    pub tx: Transaction,
    /// Fee paid by the child transaction in satoshis.
    pub child_fee: u64,
    /// Combined `parent.vsize() + child.vsize()` in virtual bytes.
    pub package_vsize: usize,
}

fn sign_cpfp_child_tx(
    p2a_outpoint: OutPoint,
    sponsor: &CpfpSponsor,
    sponsor_sk: &U256,
    script_code: &[u8],
    change_sats: u64,
) -> Result<Transaction, QsbError> {
    let mut tx = Transaction {
        version: TRUC_VERSION,
        lock_time: LockTime::ZERO,
        input: vec![
            TxIn {
                previous_output: p2a_outpoint,
                script_sig: ScriptBuf::new(),
                sequence: Sequence::ENABLE_RBF_NO_LOCKTIME,
                witness: Witness::new(), // Empty witness for BIP-433 P2A
            },
            TxIn {
                previous_output: sponsor.outpoint,
                script_sig: ScriptBuf::new(),
                sequence: Sequence::ENABLE_RBF_NO_LOCKTIME,
                witness: Witness::new(),
            },
        ],
        output: vec![TxOut {
            value: Amount::from_sat(change_sats),
            script_pubkey: sponsor.change_spk.clone(),
        }],
    };
    let z = bip143_digest(&tx, 1, script_code, sponsor.amount, u32::from(SIGHASH_ALL))?;
    let sig = ec::sign(sponsor_sk, &z)?;
    let mut w = Witness::new();
    w.push(sig);
    w.push(sponsor.pubkey);
    if let Some(inp) = tx.input.get_mut(1) {
        inp.witness = w;
    }
    Ok(tx)
}

/// Build and sign a keyless Watchtower `TRUC v3` (`<= 1,000 vB`) CPFP child spending `parent`'s
/// `P2A` output (`p2a_vout`, empty witness) together with a P2WPKH fee-sponsor UTXO signed by
/// `sponsor_sk` to raise the 1P1C package feerate to at least `target_pkg_sat_vb` sat/vB.
///
/// The sponsor needs ZERO access to vault keys or PQSB scalars. Refuses non-TRUC parents,
/// non-P2A `p2a_vout`, or insufficient sponsor funds (requiring change `>= 294` sats for P2WPKH
/// or `>= 330` sats otherwise).
pub fn build_cpfp_child(
    parent: &Transaction,
    p2a_vout: u32,
    parent_fee_sats: u64,
    sponsor: &CpfpSponsor,
    sponsor_sk: &U256,
    target_pkg_sat_vb: u64,
) -> Result<CpfpChild, QsbError> {
    if parent.version != TRUC_VERSION {
        return Err(QsbError::Shape(format!(
            "CPFP parent must be TRUC v3 (got nVersion = {})",
            parent.version.0
        )));
    }
    let parent_vb = parent.vsize();
    if parent_vb > TRUC_PARENT_MAX_VSIZE {
        return Err(QsbError::Shape(format!(
            "CPFP parent vsize {parent_vb} vB > {TRUC_PARENT_MAX_VSIZE} vB"
        )));
    }
    let anchor_out = parent
        .output
        .get(p2a_vout as usize)
        .ok_or_else(|| QsbError::Shape("p2a_vout out of range".into()))?;
    if !is_p2a(&anchor_out.script_pubkey) {
        return Err(QsbError::Shape(format!(
            "parent output {p2a_vout} is not a P2A anchor"
        )));
    }
    let total_in = sponsor
        .amount
        .checked_add(anchor_out.value.to_sat())
        .ok_or_else(|| QsbError::Shape("CPFP child input value overflow".into()))?;
    let p2a_outpoint = OutPoint {
        txid: parent.compute_txid(),
        vout: p2a_vout,
    };
    let sc = p2wpkh_script_code(&sponsor.pubkey);

    // Estimate exact child vsize with a 1-output signed prototype.
    let probe = sign_cpfp_child_tx(
        p2a_outpoint,
        sponsor,
        sponsor_sk,
        &sc,
        total_in.saturating_sub(1),
    )?;
    let est_child_vb = probe.vsize();
    let pkg_vb = parent_vb.saturating_add(est_child_vb);
    let target_rate = target_pkg_sat_vb.max(1);
    let needed_pkg_fee = u64::try_from(pkg_vb)
        .unwrap_or(u64::MAX)
        .saturating_mul(target_rate);
    let min_child_fee = u64::try_from(est_child_vb).unwrap_or(u64::MAX);
    let child_fee = needed_pkg_fee
        .saturating_sub(parent_fee_sats)
        .max(min_child_fee);
    if child_fee > total_in {
        return Err(QsbError::Shape(format!(
            "sponsor funds ({total_in} sats) insufficient for child fee ({child_fee} sats)"
        )));
    }
    let change_sats = total_in - child_fee;
    let dust = if sponsor.change_spk.is_p2wpkh() {
        294u64
    } else {
        330u64
    };
    if change_sats < dust {
        return Err(QsbError::Shape(format!(
            "sponsor change ({change_sats} sats) falls below dust ({dust} sats); provide a larger sponsor UTXO"
        )));
    }
    let final_tx = sign_cpfp_child_tx(p2a_outpoint, sponsor, sponsor_sk, &sc, change_sats)?;
    let final_child_vb = final_tx.vsize();
    if final_child_vb > TRUC_CHILD_MAX_VSIZE {
        return Err(QsbError::Shape(format!(
            "TRUC child vsize {final_child_vb} vB exceeds BIP-431 cap {TRUC_CHILD_MAX_VSIZE} vB"
        )));
    }
    Ok(CpfpChild {
        package_vsize: parent_vb.saturating_add(final_child_vb),
        tx: final_tx,
        child_fee,
    })
}

/// Assemble a `TRUC v3 + P2A` single-input `TagsH256Lock` spend and verify it through
/// [`verify_tags_h256_truc_as`] before returning it.
pub fn assemble_tags_h256_truc_as(
    lock: &TagsH256Lock,
    tx: &Transaction,
    funding: &Funding,
    sol: &TagsH256Solution,
    mode: SpendMode,
    require_solo_p2a: bool,
) -> Result<Transaction, QsbError> {
    check_truc_sighash(lock.public().layout.sighash_type)?;
    let mut signed = tx.clone();
    let witness = lock.assemble_witness(&signed, 0, funding.amount(), sol)?;
    let input = signed
        .input
        .first_mut()
        .ok_or_else(|| QsbError::Shape("no input".into()))?;
    input.witness = witness;
    verify_tags_h256_truc_as(lock.public(), funding, &signed, mode, require_solo_p2a)?;
    Ok(signed)
}

/// Verify a `TRUC v3 + P2A` `TagsH256Public` parent transaction: checks strict `SIGHASH_ALL (0x01)`,
/// `nVersion == 3`, `vsize <= 10,000 vB`, unique P2A output (`>= 240` sats when `require_solo_p2a`),
/// funding/input match, standardness, schedule disclosure + `1 <= mu <= mu_cap`, 32-byte
/// `OP_HASH256` openings and `OP_SHA256` tags, and full consensus + standard script verification.
pub fn verify_tags_h256_truc_as(
    p: &TagsH256Public,
    funding: &Funding,
    tx: &Transaction,
    mode: SpendMode,
    require_solo_p2a: bool,
) -> Result<(u32, u64), QsbError> {
    let (p2a_vout, parent_fee) = check_truc_parent(
        tx,
        funding.amount(),
        p.layout.sighash_type,
        require_solo_p2a,
    )?;
    if tx.input.len() != 1 {
        return Err(QsbError::Gate("TRUC spend must have one input".into()));
    }
    let Some(inp) = tx.input.first() else {
        return Err(QsbError::Gate("missing input".into()));
    };
    if inp.previous_output != funding.outpoint() {
        return Err(QsbError::Gate(
            "TRUC spend input does not match funding outpoint".into(),
        ));
    }
    if !inp.script_sig.is_empty() {
        return Err(QsbError::Gate(
            "P2WSH TRUC spend must have empty scriptSig".into(),
        ));
    }
    if inp.sequence != Sequence::MAX {
        return Err(QsbError::Gate(
            "TRUC parent input sequence must be final (0xffffffff)".into(),
        ));
    }
    if mode != SpendMode::TwoLevel && tx.lock_time != LockTime::ZERO {
        return Err(QsbError::Gate(
            "non-two-level TRUC spend must have lock_time == 0".into(),
        ));
    }
    let spk = p.script_pubkey();
    if funding.script_pubkey() != spk.as_slice() {
        return Err(QsbError::Gate(
            "the funding output does not pay this vault".into(),
        ));
    }
    crate::gate::verify_tags_h256_witness_and_script(p, funding, tx)?;
    Ok((p2a_vout, parent_fee))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::derive::VaultKey;
    use crate::interp::{verify_input, Flags};
    use crate::kind::TagsH256Layout;
    use crate::tags_h256::TagsH256Lock;
    use bitcoin::hashes::sha256;

    fn sha256_bytes(data: &[u8]) -> [u8; 32] {
        sha256::Hash::hash(data).to_byte_array()
    }

    fn dummy_funding(spk: Vec<u8>, amount: u64, tag: u8) -> Funding {
        let fund_tx = Transaction {
            version: Version::TWO,
            lock_time: LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint::null(),
                script_sig: ScriptBuf::from_bytes(vec![tag, 0x33, 0x4e, 0x73]),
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

    #[test]
    fn p2a_constants_and_sighash_guard() {
        assert_eq!(P2A_DUST_SATS, 240);
        assert_eq!(TRUC_VERSION, Version::non_standard(3));
        assert_eq!(p2a_script_pubkey().as_bytes(), &[0x51, 0x02, 0x4e, 0x73]);
        assert!(is_p2a(&p2a_script_pubkey()));
        assert_eq!(p2a_anchor_txout().value, Amount::from_sat(240));
        assert!(check_truc_sighash(SIGHASH_ALL).is_ok());
        let err = check_truc_sighash(SIGHASH_ALL_ANYONECANPAY).unwrap_err();
        assert!(err.to_string().contains("0x81"), "{err}");
        assert!(check_truc_sighash(0x02).is_err());
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn live_tags79_truc_v3_p2a_parent_and_cpfp_child_core26_and_tampers() {
        let lock =
            TagsH256Lock::from_key(&VaultKey([0x43; 32]), TagsH256Layout::turbo_79()).unwrap();
        let amount = 100_000_000u64;
        let funding = dummy_funding(lock.public().script_pubkey(), amount, 0x43);

        let dest_secret = U256::from_be_bytes(&sha256_bytes(b"truc-dest-sk")).reduce();
        let dest_pubkey = ec::mul_g(&dest_secret).unwrap();
        let dest_script = p2wpkh_script_pubkey(&dest_pubkey);

        // 0x81 layout MUST be rejected by build_truc_parent_tx.
        let acp_err = build_truc_parent_tx(
            &funding,
            vec![TxOut {
                value: Amount::from_sat(amount - 30_000 - P2A_DUST_SATS),
                script_pubkey: dest_script.clone(),
            }],
            P2A_DUST_SATS,
            Some([0u8; 32]),
            SIGHASH_ALL_ANYONECANPAY,
        )
        .unwrap_err();
        assert!(acp_err.to_string().contains("0x81"), "{acp_err}");

        // Build TRUC v3 + 240-sat P2A + 34-byte OP_RETURN parent for tags-79-h256-turbo.
        let base_fee = 29_000u64; // ~20 sat/vB
        let (base_tx, p2a_vout) = build_truc_parent_tx(
            &funding,
            vec![TxOut {
                value: Amount::from_sat(amount - base_fee - P2A_DUST_SATS),
                script_pubkey: dest_script,
            }],
            P2A_DUST_SATS,
            Some([0u8; 32]),
            SIGHASH_ALL,
        )
        .unwrap();
        assert_eq!(base_tx.version, TRUC_VERSION);
        assert_eq!(p2a_vout, 1);

        let threads = std::thread::available_parallelism().map_or(4, std::num::NonZero::get);
        let found = crate::tags_h256::grind(
            &lock,
            &base_tx,
            0,
            funding.amount(),
            &sha256_bytes(b"truc-p2a-turbo79-seed"),
            crate::tags_h256::GrindSlot::Mode5LockTime,
            &crate::search::Control::new(),
            threads,
        )
        .expect("live tags-79-h256-turbo TRUC v3 + P2A grind must succeed");
        let parent = assemble_tags_h256_truc_as(
            &lock,
            &found.tx,
            &funding,
            &found.sol,
            SpendMode::TwoLevel,
            true,
        )
        .unwrap();
        assert_eq!(parent.version, TRUC_VERSION);
        assert!(parent.vsize() <= TRUC_PARENT_MAX_VSIZE);

        let funding_spk = lock.public().script_pubkey();
        verify_input(&parent, 0, &funding_spk, amount, Flags::STANDARD)
            .expect("interp(STANDARD) must accept TRUC v3 parent");
        let parent_raw = bitcoin::consensus::encode::serialize(&parent);
        bitcoinconsensus::verify_with_flags(
            &funding_spk,
            amount,
            &parent_raw,
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .expect("Core 26.0 must accept tags-79-h256-turbo TRUC v3 + 240-sat P2A parent");

        // Build keyless Watchtower CPFP child bumping package to 80 sat/vB.
        let sponsor_secret = U256::from_be_bytes(&sha256_bytes(b"truc-watchtower-sk")).reduce();
        let sponsor_pubkey = ec::mul_g(&sponsor_secret).unwrap();
        let sponsor_script = p2wpkh_script_pubkey(&sponsor_pubkey);
        let wt_utxo_sats = 500_000u64;
        let sponsor = CpfpSponsor {
            outpoint: OutPoint {
                txid: bitcoin::Txid::from_byte_array([0xee; 32]),
                vout: 1,
            },
            amount: wt_utxo_sats,
            pubkey: sponsor_pubkey,
            change_spk: sponsor_script.clone(),
        };
        let cpfp =
            build_cpfp_child(&parent, p2a_vout, base_fee, &sponsor, &sponsor_secret, 80).unwrap();
        assert_eq!(cpfp.tx.version, TRUC_VERSION);
        assert!(cpfp.tx.vsize() <= TRUC_CHILD_MAX_VSIZE);
        assert!(cpfp.tx.input[0].witness.is_empty());

        // Verify BOTH child inputs (0 = P2A empty witness, 1 = P2WPKH sponsor) in Core 26.0!
        let child_raw = bitcoin::consensus::encode::serialize(&cpfp.tx);
        bitcoinconsensus::verify_with_flags(
            &P2A_BYTES,
            P2A_DUST_SATS,
            &child_raw,
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .expect("Core 26.0 must accept CPFP child input 0 (P2A empty witness)");
        bitcoinconsensus::verify_with_flags(
            sponsor_script.as_bytes(),
            wt_utxo_sats,
            &child_raw,
            None,
            1,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .expect("Core 26.0 must accept CPFP child input 1 (P2WPKH sponsor)");

        // Core 28.0 & Core 29.0 solo + 1P1C package policy must accept 240-sat P2A!
        check_truc_package(TrucPolicy::Core28, &parent, amount, SIGHASH_ALL, None).unwrap();
        check_truc_package(TrucPolicy::Core29, &parent, amount, SIGHASH_ALL, None).unwrap();
        check_truc_package(
            TrucPolicy::Core28,
            &parent,
            amount,
            SIGHASH_ALL,
            Some((&cpfp.tx, wt_utxo_sats)),
        )
        .unwrap();
        check_truc_package(
            TrucPolicy::Core29,
            &parent,
            amount,
            SIGHASH_ALL,
            Some((&cpfp.tx, wt_utxo_sats)),
        )
        .unwrap();

        // Negative tamper 1: downgrading nVersion 3 -> 2 fails Core 26.0 & check_truc_parent!
        let mut bad_ver = parent.clone();
        bad_ver.version = Version::TWO;
        assert!(check_truc_parent(&bad_ver, amount, SIGHASH_ALL, true).is_err());
        let bad_ver_raw = bitcoin::consensus::encode::serialize(&bad_ver);
        assert!(bitcoinconsensus::verify_with_flags(
            &funding_spk,
            amount,
            &bad_ver_raw,
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .is_err());

        // Negative tamper 2: mutating parent output -1 sat fails Core 26.0!
        let mut bad_parent = parent.clone();
        bad_parent.output[0].value = Amount::from_sat(bad_parent.output[0].value.to_sat() - 1);
        let bad_parent_raw = bitcoin::consensus::encode::serialize(&bad_parent);
        assert!(bitcoinconsensus::verify_with_flags(
            &funding_spk,
            amount,
            &bad_parent_raw,
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .is_err());

        // Negative tamper 3: mutating child output -1 sat fails Core 26.0!
        let mut bad_child = cpfp.tx.clone();
        bad_child.output[0].value = Amount::from_sat(bad_child.output[0].value.to_sat() - 1);
        let bad_child_raw = bitcoin::consensus::encode::serialize(&bad_child);
        assert!(bitcoinconsensus::verify_with_flags(
            sponsor_script.as_bytes(),
            wt_utxo_sats,
            &bad_child_raw,
            None,
            1,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .is_err());

        // Negative policy check: 0-sat P2A + non-zero parent fee MUST be rejected by Core 28 & 29!
        let mut bad_ephem = parent;
        bad_ephem.output[p2a_vout as usize].value = Amount::ZERO;
        assert!(check_truc_package(
            TrucPolicy::Core28,
            &bad_ephem,
            amount,
            SIGHASH_ALL,
            Some((&cpfp.tx, wt_utxo_sats)),
        )
        .is_err());
        assert!(check_truc_package(
            TrucPolicy::Core29,
            &bad_ephem,
            amount,
            SIGHASH_ALL,
            Some((&cpfp.tx, wt_utxo_sats)),
        )
        .is_err());
    }
}
