//! Production Post-Quantum Bitcoin Multisig Suite (`lygos-qsb-multisig`).
//!
//! Zero-RIPEMD (`OP_HASH256` + `OP_SHA256`), lattice-free, Bitcoin Core 26.0 verified multisig
//! protocols built cleanly on top of `lygos-qsb`:
//!
//! - [`shamir_2of3`]: Next-gen 3-phone `2-of-3` (`Turbo79`, `Tags87`, `Tags85Fast`) with 4-round
//!   3-way rotated malicious `3PC-GC` minting and `1-RT / 1-QR` (`485 B`) zero-secret `hi36`
//!   selective-opening spends (leaving 69/78 scalars unopened).
//! - [`shamir_3of5`]: Institutional `3-of-5` treasury (`Turbo79`, `Tags87`, `Tags85Fast`) with
//!   `10`-share `GF(2)` `5PC` `BGIN19` RSS (`t = 2/5`) minting & exact wire accounting plus `1-RT`
//!   `hi36` selective-opening spends (leaving 65/74 scalars unopened).
//! - [`imm_ss`]: Zero-wait `ImmSS-2of3` (`2 Phones + Stateless Pi-Zero SeedSigner`: `Balanced`,
//!   `FastCold`, `PhoneOnly`) using Hub-CMSV + Post-ENDIF `OP_CODESEPARATOR` (exact Dual-52
//!   `D_6 = 372 B / D_9 = 308 B`), stateless `<= 253 B` `SpendRequest` / `516 B` `SpendResponse`,
//!   and full `H1`–`H5` + `G1`–`G4` hardening.
//! - [`gc3pc`]: Optimized minimal-AND SHA-256d (`56,833` ANDs), `H1` Free-XOR `hi16`/`hi20`
//!   authenticated outputs (`0` extra ANDs), hardware AES-NI `GKWY20` TCCR + portable fallback,
//!   4-round malicious rotated `3PC-GC`, and hardened Dual-Execution `2PC-GC`.

pub mod gc3pc;
pub mod imm_ss;
pub mod script_core;
pub mod shamir_2of3;
pub mod shamir_3of5;

use bitcoin::hashes::{hmac, sha256, sha256d, Hash, HashEngine};
use bitcoin::secp256k1::ecdsa::Signature;
use bitcoin::secp256k1::PublicKey;
use lygos_qsb::ec;
use lygos_qsb::predicate::{self, R as PQSB_R};
use lygos_qsb::sha256::{compress, compress_x4, sha256_of_32, sha256_of_32_x4, state_bytes, IV};
use lygos_qsb::tx::SIGHASH_ALL;
use lygos_qsb::u256::{N as SECP_N, U256};
use lygos_qsb::QsbError;
use serde::{Deserialize, Serialize};
use zeroize::Zeroizing;

/// Unified error type for all multisig setup, MPC, grinding, wire, and consensus checks.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum MultisigError {
    /// Underlying `lygos-qsb` core error.
    #[error("qsb: {0}")]
    Qsb(#[from] QsbError),
    /// Rejected all-zero or duplicate seed / session identifier (`H3`/`G3`).
    #[error("invalid seed or session: {0}")]
    InvalidSeed(String),
    /// Single-use burn guard rejected a second distinct spend attempt (`H2`).
    #[error("vault already spent/burned for another txid: {0}")]
    VaultAlreadySpent(String),
    /// Wire deserialization exceeded static DoS bounds or was truncated (`G2`).
    #[error("wire bounds or codec error: {0}")]
    Wire(String),
    /// Cryptographic authentication failure (MAC, hash, commitment, or `H1` check).
    #[error("authentication failed: {0}")]
    Auth(String),
    /// Setup parameter, prefix separation, or script audit violation.
    #[error("setup: {0}")]
    Setup(String),
    /// Invalid transaction shape or canonical policy violation.
    #[error("shape: {0}")]
    Shape(String),
    /// Invalid PQSB solution, schedule, or multiplicity bound.
    #[error("solution: {0}")]
    Solution(String),
    /// Script interpreter / consensus gate rejection.
    #[error("gate: {0}")]
    Gate(String),
    /// Arithmetic or parameter range error (including `H4` `d <= 56` guard).
    #[error("range: {0}")]
    Range(String),
    /// Search exhausted or cancelled.
    #[error("search: {0}")]
    Search(String),
}

/// Fixed byte length of `DER(R, s, 0x01)` for aligned 240-bit cell scalars.
pub const PQSB_DER60_LEN: usize = 60;
/// Minimum 16-bit aligned cell prefix (`> L_59 >> 240`, guarantees 60 B low-S DER).
pub const MIN_ALIGNED_CELL_PREFIX: u16 = 0x0100;
/// Maximum 16-bit aligned cell prefix (`< (n/2 - L_59) >> 240`).
pub const MAX_ALIGNED_CELL_PREFIX: u16 = 0x7f7e;
/// Minimum pairwise spacing between aligned cell prefixes (`> 2 * L_59 >> 240`).
pub const MIN_ALIGNED_CELL_STEP: u16 = 0x0101;
/// Hard cap on commitments in a single MPC batch (`G2`).
pub const MAX_MPC_COMMITMENTS: usize = 126;
/// Maximum satoshi supply (`21_000_000 BTC`).
pub const MAX_MONEY: u64 = 2_100_000_000_000_000;
/// Safe dust threshold for canonical output checks (`H2`).
pub const MIN_NON_DUST_SATS: u64 = 294;

/// Constant-time equality over equal-length byte slices.
#[inline]
pub fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

/// Enforce non-zero 32-byte entropy (`H3`/`G3`).
pub fn require_nonzero_seed(seed: &[u8; 32], label: &str) -> Result<(), MultisigError> {
    if ct_eq(seed, &[0u8; 32]) {
        return Err(MultisigError::InvalidSeed(format!(
            "{label} must be non-zero entropy"
        )));
    }
    Ok(())
}

/// Single SHA-256 digest.
#[inline]
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    sha256::Hash::hash(data).to_byte_array()
}

/// Multi-part SHA-256 digest.
pub fn sha256_parts(parts: &[&[u8]]) -> [u8; 32] {
    let mut e = sha256::HashEngine::default();
    for p in parts {
        e.input(p);
    }
    sha256::Hash::from_engine(e).to_byte_array()
}

/// Double SHA-256 (`OP_HASH256`).
#[inline]
pub fn hash256_bytes(data: &[u8]) -> [u8; 32] {
    sha256d::Hash::hash(data).to_byte_array()
}

/// HMAC-SHA256 wrapped in `Zeroizing`.
pub fn hmac_sha256(key: &[u8], parts: &[&[u8]]) -> Zeroizing<[u8; 32]> {
    let mut e = hmac::HmacEngine::<sha256::Hash>::new(key);
    for p in parts {
        e.input(p);
    }
    Zeroizing::new(hmac::Hmac::<sha256::Hash>::from_engine(e).to_byte_array())
}

/// Validate a compressed 33-byte secp256k1 public key as a real point on the curve (`H5`).
pub fn validate_compressed_pubkey(pk: &[u8; 33], label: &str) -> Result<(), MultisigError> {
    if !matches!(pk[0], 0x02 | 0x03) {
        return Err(MultisigError::Setup(format!(
            "{label}: invalid compressed pubkey prefix 0x{:02x}",
            pk[0]
        )));
    }
    PublicKey::from_slice(pk)
        .map_err(|_| MultisigError::Setup(format!("{label}: invalid secp256k1 curve point")))?;
    Ok(())
}

/// Derive an independent ECDSA keypair `(sk_bytes, compressed_pk)` from a non-zero seed & domain.
pub fn derive_ecdsa_keypair(
    seed: &[u8; 32],
    domain: &[u8],
) -> Result<(Zeroizing<[u8; 32]>, [u8; 33]), MultisigError> {
    require_nonzero_seed(seed, "ecdsa_seed")?;
    for ctr in 0u32..1024 {
        let d = hmac_sha256(seed, &[domain, &ctr.to_be_bytes()]);
        let u = Zeroizing::new(U256::from_be_bytes(&d));
        if !u.is_zero() && *u < SECP_N {
            let pk = ec::mul_g(&u)?;
            return Ok((d, pk));
        }
    }
    Err(MultisigError::Setup(
        "failed to derive ECDSA keypair".into(),
    ))
}

/// Sign `digest` with `sk_bytes`, returning a normalized low-S 64-byte compact ECDSA signature.
pub fn sign_compact_ecdsa(
    sk_bytes: &[u8; 32],
    digest: &[u8; 32],
) -> Result<[u8; 64], MultisigError> {
    let sk_u = Zeroizing::new(U256::from_be_bytes(sk_bytes).reduce());
    let der_with_sighash = ec::sign(&sk_u, digest)?;
    let der = der_with_sighash
        .strip_suffix(&[SIGHASH_ALL])
        .ok_or_else(|| MultisigError::Gate("ECDSA signature missing SIGHASH_ALL suffix".into()))?;
    let sig = Signature::from_der(der)
        .map_err(|_| MultisigError::Gate("failed to parse signed DER signature".into()))?;
    Ok(sig.serialize_compact())
}

/// Convert a 64-byte compact ECDSA signature to strict low-S DER + `SIGHASH_ALL`.
pub fn compact_ecdsa_to_der_sighash(compact: &[u8; 64]) -> Result<Vec<u8>, MultisigError> {
    let mut sig = Signature::from_compact(compact)
        .map_err(|_| MultisigError::Shape("invalid 64-byte compact ECDSA signature".into()))?;
    sig.normalize_s();
    let mut out = sig.serialize_der().to_vec();
    out.push(SIGHASH_ALL);
    Ok(out)
}

/// Encode `DER(R, s_be, 0x01)` as the exact 60-byte PQSB signature preimage.
pub fn encode_pqsb_der60(s_be: &[u8; 32]) -> Result<[u8; PQSB_DER60_LEN], MultisigError> {
    if s_be[0] > 0x7f || (s_be[0] == 0x00 && s_be[1] < 0x80) {
        return Err(MultisigError::Range(
            "scalar outside strict 60B low-S PQSB DER range".into(),
        ));
    }
    let mut out = [0u8; PQSB_DER60_LEN];
    out[0] = 0x30;
    out[1] = 0x39;
    out[2] = 0x02;
    out[3] = 0x15;
    out[4..25].copy_from_slice(&PQSB_R.to_be_bytes()[11..32]);
    out[25] = 0x02;
    out[26] = 0x20;
    out[27..59].copy_from_slice(s_be);
    out[59] = SIGHASH_ALL;
    Ok(out)
}

/// Reference commitment `SHA-256d(DER(R, s_be, 0x01))` (`OP_HASH256`).
pub fn reference_commitment_der60(s_be: &[u8; 32]) -> Result<[u8; 32], MultisigError> {
    let der = Zeroizing::new(encode_pqsb_der60(s_be)?);
    Ok(hash256_bytes(&*der))
}

/// Reference deferred tag `SHA-256(DER(R, s_be, 0x01))` (`OP_SHA256`).
pub fn reference_tag_der60(s_be: &[u8; 32]) -> Result<[u8; 32], MultisigError> {
    let der = Zeroizing::new(encode_pqsb_der60(s_be)?);
    Ok(sha256_bytes(&*der))
}

/// Deterministically derive `n` evenly spaced aligned 16-bit cell prefixes in `[0x0100, 0x7f7e]`.
pub fn derive_aligned_cell_prefixes(n: usize) -> Result<Vec<u16>, MultisigError> {
    if n == 0 || n > MAX_MPC_COMMITMENTS {
        return Err(MultisigError::Range(format!(
            "aligned cell count must be in 1..={MAX_MPC_COMMITMENTS}, got {n}"
        )));
    }
    let span = usize::from(MAX_ALIGNED_CELL_PREFIX - MIN_ALIGNED_CELL_PREFIX);
    let step = if n == 1 {
        usize::from(MIN_ALIGNED_CELL_STEP)
    } else {
        span / n
    };
    if step < usize::from(MIN_ALIGNED_CELL_STEP) {
        return Err(MultisigError::Range(format!(
            "cannot separate {n} aligned cells by >= {MIN_ALIGNED_CELL_STEP:#06x}"
        )));
    }
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let p = usize::from(MIN_ALIGNED_CELL_PREFIX) + i * step;
        let p16 = u16::try_from(p)
            .map_err(|_| MultisigError::Range("aligned cell prefix overflow".into()))?;
        out.push(p16);
    }
    Ok(out)
}

/// Validate caller-supplied aligned cell prefixes (`G4`).
pub fn validate_aligned_cell_prefixes(prefixes: &[u16]) -> Result<(), MultisigError> {
    if prefixes.is_empty() || prefixes.len() > MAX_MPC_COMMITMENTS {
        return Err(MultisigError::Setup(format!(
            "aligned cell prefix count must be in 1..={MAX_MPC_COMMITMENTS}, got {}",
            prefixes.len()
        )));
    }
    let mut sorted = prefixes.to_vec();
    sorted.sort_unstable();
    for &p in &sorted {
        if !(MIN_ALIGNED_CELL_PREFIX..=MAX_ALIGNED_CELL_PREFIX).contains(&p) {
            return Err(MultisigError::Setup(format!(
                "aligned cell prefix {p:#06x} outside [{MIN_ALIGNED_CELL_PREFIX:#06x}..={MAX_ALIGNED_CELL_PREFIX:#06x}]"
            )));
        }
    }
    for pair in sorted.windows(2) {
        if pair[1].saturating_sub(pair[0]) < MIN_ALIGNED_CELL_STEP {
            return Err(MultisigError::Setup(format!(
                "aligned cell prefixes {:#06x} and {:#06x} violate 2*L_59 separation",
                pair[0], pair[1]
            )));
        }
    }
    Ok(())
}

/// Hiding & binding commitment for unbiased multi-party joint seed agreement.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct JointSeedCommit {
    pub commitment: [u8; 32],
}

/// Commit to a party's non-zero 32-byte seed share.
pub fn commit_joint_seed_share(
    party_tag: &[u8],
    share: &[u8; 32],
) -> Result<JointSeedCommit, MultisigError> {
    require_nonzero_seed(share, "joint_seed_share")?;
    let commitment = sha256_parts(&[
        b"lqsb/multisig/joint-seed-commit/v1",
        &(party_tag.len() as u64).to_le_bytes(),
        party_tag,
        share,
    ]);
    Ok(JointSeedCommit { commitment })
}

/// Verify two seed-share commitments and derive the unbiased 32-byte joint seed (`H3`/`G3`).
pub fn finalize_joint_seed(
    commit_a: &JointSeedCommit,
    tag_a: &[u8],
    share_a: &[u8; 32],
    commit_b: &JointSeedCommit,
    tag_b: &[u8],
    share_b: &[u8; 32],
) -> Result<[u8; 32], MultisigError> {
    let exp_a = commit_joint_seed_share(tag_a, share_a)?;
    if !ct_eq(&exp_a.commitment, &commit_a.commitment) {
        return Err(MultisigError::Auth(
            "party A joint seed commitment mismatch".into(),
        ));
    }
    let exp_b = commit_joint_seed_share(tag_b, share_b)?;
    if !ct_eq(&exp_b.commitment, &commit_b.commitment) {
        return Err(MultisigError::Auth(
            "party B joint seed commitment mismatch".into(),
        ));
    }
    if ct_eq(share_a, share_b) {
        return Err(MultisigError::InvalidSeed(
            "joint seed shares must be distinct".into(),
        ));
    }
    Ok(sha256_parts(&[
        b"lqsb/multisig/joint-seed/v1",
        share_a,
        share_b,
    ]))
}

/// Derive and Fisher-Yates permute `n` aligned cell prefixes using a non-zero joint seed.
pub fn permute_aligned_cell_prefixes(
    n: usize,
    joint_seed: &[u8; 32],
) -> Result<Vec<u16>, MultisigError> {
    require_nonzero_seed(joint_seed, "prefix_joint_seed")?;
    let mut prefixes = derive_aligned_cell_prefixes(n)?;
    for (ctr, i) in (1..prefixes.len()).rev().enumerate() {
        let d = sha256_parts(&[
            b"lqsb/multisig/prefix-perm/v1",
            joint_seed,
            &(ctr as u64).to_le_bytes(),
        ]);
        let mut r_bytes = [0u8; 8];
        r_bytes.copy_from_slice(&d[..8]);
        let j = usize::try_from(u64::from_le_bytes(r_bytes) % (i as u64 + 1)).unwrap_or(0);
        prefixes.swap(i, j);
    }
    validate_aligned_cell_prefixes(&prefixes)?;
    Ok(prefixes)
}

// ================================================================================================
// `hi36` / `hi32` Precision-Safe Target Helpers (`H4` Hardened)
// ================================================================================================

/// Mask for the 36-bit top slice (`0x0F_FFFF_FFFF`).
pub const HI36_MASK: u64 = (1u64 << 36) - 1;

/// Extract top 36 bits of a 256-bit big-endian scalar `s_be` (`s >> 220`):
/// bytes `0..4` (`32` bits) concatenated with the upper nibble of byte `4` (`4` bits).
#[inline]
pub fn extract_hi36_be(s_be: &[u8; 32]) -> u64 {
    let top32 = u64::from(u32::from_be_bytes([s_be[0], s_be[1], s_be[2], s_be[3]]));
    let nib4 = u64::from(s_be[4] >> 4);
    (top32 << 4) | nib4
}

/// Extract top 36 bits of a `U256` (`u >> 220`).
#[inline]
pub fn extract_hi36_u256(u: &U256) -> u64 {
    // Limb 3 holds bits 192..255; shifting right by 28 yields bits 220..255 (exact 36 bits).
    (u.0[3] >> 28) & HI36_MASK
}

/// Pack a slice of 36-bit targets into exact `ceil(values.len() * 36 / 8)` bytes
/// (`351 B` for `N = 78`, `333 B` for `N = 74`).
pub fn pack_hi36_slice(values: &[u64]) -> Result<Vec<u8>, MultisigError> {
    if values.len() > MAX_MPC_COMMITMENTS {
        return Err(MultisigError::Wire(format!(
            "hi36 count {} exceeds cap {MAX_MPC_COMMITMENTS}",
            values.len()
        )));
    }
    let out_len = (values.len() * 36).div_ceil(8);
    let mut out = Vec::with_capacity(out_len);
    let mut i = 0usize;
    while i < values.len() {
        let a = values[i];
        if a > HI36_MASK {
            return Err(MultisigError::Range(format!(
                "hi36[{i}] = {a:#x} exceeds 36 bits"
            )));
        }
        if i + 1 < values.len() {
            let b = values[i + 1];
            if b > HI36_MASK {
                return Err(MultisigError::Range(format!(
                    "hi36[{}] = {b:#x} exceeds 36 bits",
                    i + 1
                )));
            }
            // Pack two 36-bit values (72 bits = 9 bytes) big-endian.
            out.push((a >> 28) as u8);
            out.push((a >> 20) as u8);
            out.push((a >> 12) as u8);
            out.push((a >> 4) as u8);
            out.push((((a & 0x0f) << 4) | (b >> 32)) as u8);
            out.push((b >> 24) as u8);
            out.push((b >> 16) as u8);
            out.push((b >> 8) as u8);
            out.push(b as u8);
            i += 2;
        } else {
            // Trailing single 36-bit value -> 5 bytes (low 4 bits zero).
            out.push((a >> 28) as u8);
            out.push((a >> 20) as u8);
            out.push((a >> 12) as u8);
            out.push((a >> 4) as u8);
            out.push(((a & 0x0f) << 4) as u8);
            i += 1;
        }
    }
    debug_assert_eq!(out.len(), out_len);
    Ok(out)
}

/// Unpack `count` 36-bit targets from their packed binary representation (`G2` bounded).
pub fn unpack_hi36_slice(bytes: &[u8], count: usize) -> Result<Vec<u64>, MultisigError> {
    if count == 0 || count > MAX_MPC_COMMITMENTS {
        return Err(MultisigError::Wire(format!(
            "hi36 unpack count {count} outside 1..={MAX_MPC_COMMITMENTS}"
        )));
    }
    let expected = (count * 36).div_ceil(8);
    if bytes.len() != expected {
        return Err(MultisigError::Wire(format!(
            "packed hi36 length {} != expected {expected} for count {count}",
            bytes.len()
        )));
    }
    let mut out = Vec::with_capacity(count);
    let mut pos = 0usize;
    let mut rem = count;
    while rem >= 2 {
        let a = (u64::from(bytes[pos]) << 28)
            | (u64::from(bytes[pos + 1]) << 20)
            | (u64::from(bytes[pos + 2]) << 12)
            | (u64::from(bytes[pos + 3]) << 4)
            | u64::from(bytes[pos + 4] >> 4);
        let b = (u64::from(bytes[pos + 4] & 0x0f) << 32)
            | (u64::from(bytes[pos + 5]) << 24)
            | (u64::from(bytes[pos + 6]) << 16)
            | (u64::from(bytes[pos + 7]) << 8)
            | u64::from(bytes[pos + 8]);
        out.push(a);
        out.push(b);
        pos += 9;
        rem -= 2;
    }
    if rem == 1 {
        if (bytes[pos + 4] & 0x0f) != 0 {
            return Err(MultisigError::Wire(
                "non-zero trailing padding nibble in packed hi36".into(),
            ));
        }
        let a = (u64::from(bytes[pos]) << 28)
            | (u64::from(bytes[pos + 1]) << 20)
            | (u64::from(bytes[pos + 2]) << 12)
            | (u64::from(bytes[pos + 3]) << 4)
            | u64::from(bytes[pos + 4] >> 4);
        out.push(a);
    }
    Ok(out)
}

/// Checked `hi32` strict interior interval `[a_hi + 2, l_hi - 2]` (`H4` hardened!).
///
/// Strictly rejects `d <= 56` (where `L_d >> 224 == 0`, preventing `l_hi - 2` underflow or
/// inverted bounds) and any `d` outside valid PQSB bounds.
pub fn hi32_safe_bounds(d: u8) -> Result<(u32, u32), MultisigError> {
    if d <= 56 {
        return Err(MultisigError::Range(format!(
            "hi32 target matching requires d >= 57 (got d = {d}; prevents H4 l_hi - 2 underflow)"
        )));
    }
    let (a_b, l_b) = predicate::bounds(d)?;
    let a_hi = u32::try_from(a_b.0[3] >> 32)
        .map_err(|_| MultisigError::Range("hi32 a_hi overflow".into()))?;
    let l_hi = u32::try_from(l_b.0[3] >> 32)
        .map_err(|_| MultisigError::Range("hi32 l_hi overflow".into()))?;
    let min_rad = a_hi
        .checked_add(2)
        .ok_or_else(|| MultisigError::Range("hi32 min_rad overflow".into()))?;
    let max_rad = l_hi.checked_sub(2).ok_or_else(|| {
        MultisigError::Range(format!(
            "hi32 l_hi underflow for d = {d} (l_hi = {l_hi} < 2)"
        ))
    })?;
    if min_rad > max_rad {
        return Err(MultisigError::Range(format!(
            "hi32 strict interior interval empty for d = {d}: [{min_rad}, {max_rad}]"
        )));
    }
    Ok((min_rad, max_rad))
}

/// Checked `hi36` strict interior interval `[a_hi36 + 2, l_hi36 - 2]` (`H4` hardened!).
///
/// Preserves `99.8%` of the `d = 57` window (`[10, 2045]`) and even supports `d = 56` (`[2, 5]`)
/// without underflow, while cleanly rejecting `d <= 55`.
pub fn hi36_safe_bounds(d: u8) -> Result<(u64, u64), MultisigError> {
    if d <= 55 {
        return Err(MultisigError::Range(format!(
            "hi36 target matching requires d >= 56 (got d = {d}; prevents H4 underflow)"
        )));
    }
    let (a_b, l_b) = predicate::bounds(d)?;
    let a_hi = extract_hi36_u256(&a_b);
    let l_hi = extract_hi36_u256(&l_b);
    let min_rad = a_hi
        .checked_add(2)
        .ok_or_else(|| MultisigError::Range("hi36 min_rad overflow".into()))?;
    let max_rad = l_hi.checked_sub(2).ok_or_else(|| {
        MultisigError::Range(format!(
            "hi36 l_hi underflow for d = {d} (l_hi = {l_hi} < 2)"
        ))
    })?;
    if min_rad > max_rad {
        return Err(MultisigError::Range(format!(
            "hi36 strict interior interval empty for d = {d}: [{min_rad}, {max_rad}]"
        )));
    }
    Ok((min_rad, max_rad))
}

/// Build a sorted circular lookup table of `(hi36_signed, idx, sign)` entries from `hi36[0..N]`.
///
/// Note: `secp256k1::N` starts with `0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFE...`, so for
/// the top 36 bits, `(N - s) >> 220 == (!hi36(s) & HI36_MASK)` up to at most `1` LSB (covered by
/// the `±2` strict interior margin in [`hi36_safe_bounds`]).
pub fn build_hi36_table(hi36_targets: &[u64]) -> Vec<(u64, usize, i8)> {
    let mut sorted = Vec::with_capacity(hi36_targets.len() * 2);
    for (idx, &h) in hi36_targets.iter().enumerate() {
        let h_clamped = h & HI36_MASK;
        sorted.push((h_clamped, idx, 1i8));
        sorted.push(((!h_clamped) & HI36_MASK, idx, -1i8));
    }
    sorted.sort_unstable_by_key(|&(k, _, _)| k);
    sorted
}

/// Build a sorted circular lookup table of `(hi32_signed, idx, sign)` entries from `hi32[0..N]`.
pub fn build_hi32_table(hi32_targets: &[u32]) -> Vec<(u32, usize, i8)> {
    let mut sorted = Vec::with_capacity(hi32_targets.len() * 2);
    for (idx, &h) in hi32_targets.iter().enumerate() {
        sorted.push((h, idx, 1i8));
        sorted.push((!h, idx, -1i8));
    }
    sorted.sort_unstable_by_key(|&(k, _, _)| k);
    sorted
}

/// Circular distance lookup over a sorted `hi36` table.
#[inline]
pub fn lookup_hi36_strict(
    sorted: &[(u64, usize, i8)],
    neg_dist_top36: u64,
    min_rad: u64,
    max_rad: u64,
) -> Option<(usize, i8)> {
    let n = sorted.len();
    if n == 0 || min_rad > max_rad {
        return None;
    }
    let pos = sorted.partition_point(|&(k, _, _)| k < neg_dist_top36);
    let below = if pos == 0 { n - 1 } else { pos - 1 };
    let above = if pos == n { 0 } else { pos };
    for idx in [below, above] {
        let (k, ent, sgn) = sorted[idx];
        let d = neg_dist_top36.wrapping_sub(k) & HI36_MASK;
        let circ = d.min(d.wrapping_neg() & HI36_MASK);
        if (min_rad..=max_rad).contains(&circ) {
            return Some((ent, sgn));
        }
    }
    None
}

/// Circular distance lookup over a sorted `hi32` table.
#[inline]
pub fn lookup_hi32_strict(
    sorted: &[(u32, usize, i8)],
    neg_dist_top32: u32,
    min_rad: u32,
    max_rad: u32,
) -> Option<(usize, i8)> {
    let n = sorted.len();
    if n == 0 || min_rad > max_rad {
        return None;
    }
    let pos = sorted.partition_point(|&(k, _, _)| k < neg_dist_top32);
    let below = if pos == 0 { n - 1 } else { pos - 1 };
    let above = if pos == n { 0 } else { pos };
    for idx in [below, above] {
        let (k, ent, sgn) = sorted[idx];
        let d = neg_dist_top32.wrapping_sub(k);
        let circ = d.min(d.wrapping_neg());
        if (min_rad..=max_rad).contains(&circ) {
            return Some((ent, sgn));
        }
    }
    None
}

// ================================================================================================
// Fast 4-Way Midstate BIP-143 Preimage Hasher (SHA-NI Accelerated via `lygos-qsb`)
// ================================================================================================

/// Precomputed SHA-256 midstate for a BIP-143 preimage varying only the 4-byte `nLockTime`
/// located at `preimage.len() - 8 .. preimage.len() - 4`.
#[derive(Clone)]
pub struct FastPreimage4 {
    midstate: [u32; 8],
    /// Tail block(s) after the midstate; either 1 block (when `nLockTime` and padding fit in 64 B)
    /// or 2 blocks (when `pre.len() % 64 > 55`).
    tail_blocks: Vec<[u8; 64]>,
    /// Byte offset of `nLockTime` inside `tail_blocks[0]`.
    lt_offset_in_tail: usize,
}

impl FastPreimage4 {
    /// Build a fast midstate hasher for `preimage` with `nLockTime` at `preimage.len() - 8`.
    pub fn from_bip143_preimage(preimage: &[u8]) -> Result<Self, MultisigError> {
        if preimage.len() < 8 {
            return Err(MultisigError::Setup("BIP-143 preimage too short".into()));
        }
        let lt_pos = preimage.len() - 8;
        let full_prefix_blocks = lt_pos / 64;
        let prefix_bytes = full_prefix_blocks * 64;

        let mut midstate = IV;
        for blk in preimage[..prefix_bytes].as_chunks::<64>().0 {
            compress(&mut midstate, blk);
        }

        let rem = &preimage[prefix_bytes..];
        let mut padded = Vec::with_capacity(rem.len() + 72);
        padded.extend_from_slice(rem);
        padded.push(0x80);
        while padded.len() % 64 != 56 {
            padded.push(0x00);
        }
        let bit_len = (preimage.len() as u64) * 8;
        padded.extend_from_slice(&bit_len.to_be_bytes());

        let tail_blocks: Vec<[u8; 64]> = padded.as_chunks::<64>().0.to_vec();
        let lt_offset_in_tail = lt_pos - prefix_bytes;
        if lt_offset_in_tail + 4 > 64 {
            return Err(MultisigError::Setup(
                "nLockTime straddles block boundary unexpectedly".into(),
            ));
        }

        Ok(Self {
            midstate,
            tail_blocks,
            lt_offset_in_tail,
        })
    }

    /// Compute one BIP-143 double-SHA256 digest for `locktime_le`.
    #[inline]
    pub fn digest_one(&self, locktime_le: [u8; 4]) -> [u8; 32] {
        let mut state = self.midstate;
        let mut b0 = self.tail_blocks[0];
        let off = self.lt_offset_in_tail;
        b0[off..off + 4].copy_from_slice(&locktime_le);
        compress(&mut state, &b0);
        for blk in &self.tail_blocks[1..] {
            compress(&mut state, blk);
        }
        let inner = state_bytes(&state);
        sha256_of_32(&inner)
    }

    /// Compute 4 BIP-143 double-SHA256 digests in parallel via SHA-NI `compress_x4` + `sha256_of_32_x4`.
    #[inline]
    pub fn digest_x4(&self, locktimes_le: [[u8; 4]; 4]) -> [[u8; 32]; 4] {
        let mut states = [self.midstate; 4];
        let mut b0 = [self.tail_blocks[0]; 4];
        let off = self.lt_offset_in_tail;
        for (blk, lt) in b0.iter_mut().zip(&locktimes_le) {
            blk[off..off + 4].copy_from_slice(lt);
        }
        compress_x4(&mut states, [&b0[0], &b0[1], &b0[2], &b0[3]]);
        for blk in &self.tail_blocks[1..] {
            compress_x4(&mut states, [blk, blk, blk, blk]);
        }
        let inners = [
            state_bytes(&states[0]),
            state_bytes(&states[1]),
            state_bytes(&states[2]),
            state_bytes(&states[3]),
        ];
        sha256_of_32_x4([&inners[0], &inners[1], &inners[2], &inners[3]])
    }
}

/// Derive a valid stealth `nSequence` (`0x8000_0000..=0xFFFF_FFFD`: BIP-68 disabled, RBF enabled,
/// non-final so `nLockTime` is active) for `(search_seed, epoch)`.
pub fn stealth_epoch_sequence(search_seed: &[u8; 32], epoch: u64) -> Result<u32, MultisigError> {
    require_nonzero_seed(search_seed, "search_seed")?;
    let h = sha256_parts(&[
        b"lqsb/multisig/stealth-seq/v1",
        search_seed,
        &epoch.to_le_bytes(),
    ]);
    let raw = u32::from_le_bytes([h[0], h[1], h[2], h[3]]);
    // Map into 0x8000_0000..=0xFFFF_FFFD (range size 0x7FFF_FFFE).
    let seq = 0x8000_0000u32 | (raw % 0x7FFF_FFFEu32);
    Ok(seq)
}

/// Derive a uniform 32-bit epoch XOR mask for locktime scanning.
pub fn stealth_epoch_mask(search_seed: &[u8; 32], epoch: u64) -> u32 {
    let h = sha256_parts(&[
        b"lqsb/multisig/stealth-mask/v1",
        search_seed,
        &epoch.to_le_bytes(),
    ]);
    u32::from_le_bytes([h[0], h[1], h[2], h[3]])
}

/// Check stealth `nSequence` (`0x8000_0000..=0xFFFF_FFFD`).
#[inline]
pub const fn is_valid_stealth_sequence(seq: u32) -> bool {
    seq >= 0x8000_0000 && seq <= 0xFFFF_FFFD
}

/// Check consensus-final past block-height `nLockTime` (`1..=500_000_000 - 1`, typically `< tip`).
#[inline]
pub const fn is_valid_stealth_locktime(lt: u32) -> bool {
    lt < 500_000_000
}

// ================================================================================================
// Bounded Wire Reader (`G2`: DoS-Safe Deserialization)
// ================================================================================================

/// Bounds-checked binary cursor enforcing static byte & element caps before allocation (`G2`).
pub struct WireReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    pub fn new(buf: &'a [u8], max_total_bytes: usize) -> Result<Self, MultisigError> {
        if buf.len() > max_total_bytes {
            return Err(MultisigError::Wire(format!(
                "wire payload {} B exceeds cap {max_total_bytes} B",
                buf.len()
            )));
        }
        Ok(Self { buf, pos: 0 })
    }

    pub const fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    pub fn read_u8(&mut self) -> Result<u8, MultisigError> {
        let b = *self
            .buf
            .get(self.pos)
            .ok_or_else(|| MultisigError::Wire("unexpected EOF reading u8".into()))?;
        self.pos += 1;
        Ok(b)
    }

    pub fn read_u16_be(&mut self) -> Result<u16, MultisigError> {
        let s = self.read_exact::<2>()?;
        Ok(u16::from_be_bytes(s))
    }

    pub fn read_u32_be(&mut self) -> Result<u32, MultisigError> {
        let s = self.read_exact::<4>()?;
        Ok(u32::from_be_bytes(s))
    }

    pub fn read_u64_be(&mut self) -> Result<u64, MultisigError> {
        let s = self.read_exact::<8>()?;
        Ok(u64::from_be_bytes(s))
    }

    pub fn read_varint(&mut self) -> Result<u64, MultisigError> {
        let first = self.read_u8()?;
        match first {
            0..=0xfc => Ok(u64::from(first)),
            0xfd => {
                let b = self.read_exact::<2>()?;
                let v = u16::from_le_bytes(b);
                if v < 0xfd {
                    return Err(MultisigError::Wire("non-canonical varint".into()));
                }
                Ok(u64::from(v))
            }
            0xfe => {
                let b = self.read_exact::<4>()?;
                let v = u32::from_le_bytes(b);
                if v < 0x10000 {
                    return Err(MultisigError::Wire("non-canonical varint".into()));
                }
                Ok(u64::from(v))
            }
            0xff => {
                let b = self.read_exact::<8>()?;
                let v = u64::from_le_bytes(b);
                if v <= u64::from(u32::MAX) {
                    return Err(MultisigError::Wire("non-canonical varint".into()));
                }
                Ok(v)
            }
        }
    }

    pub fn read_exact<const N: usize>(&mut self) -> Result<[u8; N], MultisigError> {
        let end = self
            .pos
            .checked_add(N)
            .ok_or_else(|| MultisigError::Wire("cursor overflow".into()))?;
        let slice = self
            .buf
            .get(self.pos..end)
            .ok_or_else(|| MultisigError::Wire(format!("unexpected EOF reading {N} bytes")))?;
        let mut out = [0u8; N];
        out.copy_from_slice(slice);
        self.pos = end;
        Ok(out)
    }

    pub fn read_bytes_capped(
        &mut self,
        len: usize,
        max_len: usize,
    ) -> Result<Vec<u8>, MultisigError> {
        if len > max_len {
            return Err(MultisigError::Wire(format!(
                "wire field length {len} exceeds cap {max_len}"
            )));
        }
        let end = self
            .pos
            .checked_add(len)
            .ok_or_else(|| MultisigError::Wire("cursor overflow".into()))?;
        let slice = self
            .buf
            .get(self.pos..end)
            .ok_or_else(|| MultisigError::Wire(format!("unexpected EOF reading {len} bytes")))?;
        self.pos = end;
        Ok(slice.to_vec())
    }

    pub fn finish(&self) -> Result<(), MultisigError> {
        if self.pos != self.buf.len() {
            return Err(MultisigError::Wire(format!(
                "trailing {} unparsed wire bytes",
                self.buf.len() - self.pos
            )));
        }
        Ok(())
    }
}

/// Write a Bitcoin compact-size `VarInt`.
pub fn write_varint(out: &mut Vec<u8>, v: u64) {
    if v < 0xfd {
        out.push(v as u8);
    } else if v <= 0xffff {
        out.push(0xfd);
        out.extend_from_slice(&(v as u16).to_le_bytes());
    } else if v <= u64::from(u32::MAX) {
        out.push(0xfe);
        out.extend_from_slice(&(v as u32).to_le_bytes());
    } else {
        out.push(0xff);
        out.extend_from_slice(&v.to_le_bytes());
    }
}

/// Canonical transaction sanity check shared by `open_for_spend` (`H2`) and `SeedSigner`.
pub fn validate_canonical_spend_tx(
    tx: &bitcoin::Transaction,
    input_idx: usize,
    funding_amount: u64,
) -> Result<(), MultisigError> {
    if tx.version < bitcoin::transaction::Version::TWO {
        return Err(MultisigError::Shape(
            "canonical spend requires tx.version >= 2".into(),
        ));
    }
    if input_idx >= tx.input.len() {
        return Err(MultisigError::Shape("input_idx out of bounds".into()));
    }
    if tx.output.is_empty() || tx.output.len() > 8 {
        return Err(MultisigError::Shape(format!(
            "canonical spend requires 1..=8 outputs, got {}",
            tx.output.len()
        )));
    }
    if funding_amount == 0 || funding_amount > MAX_MONEY {
        return Err(MultisigError::Shape(format!(
            "funding_amount {funding_amount} outside valid money range"
        )));
    }
    let inp = &tx.input[input_idx];
    let seq = inp.sequence.to_consensus_u32();
    if !is_valid_stealth_sequence(seq) {
        return Err(MultisigError::Shape(format!(
            "nSequence {seq:#010x} outside valid stealth range 0x8000_0000..=0xFFFF_FFFD"
        )));
    }
    let lt = tx.lock_time.to_consensus_u32();
    if !is_valid_stealth_locktime(lt) {
        return Err(MultisigError::Shape(format!(
            "nLockTime {lt} outside valid block-height domain (< 500_000_000)"
        )));
    }
    let mut total_out = 0u64;
    for (i, o) in tx.output.iter().enumerate() {
        let v = o.value.to_sat();
        if !(MIN_NON_DUST_SATS..=MAX_MONEY).contains(&v) {
            return Err(MultisigError::Shape(format!(
                "output[{i}] value {v} sat outside [{MIN_NON_DUST_SATS}..={MAX_MONEY}]"
            )));
        }
        if o.script_pubkey.is_empty() || o.script_pubkey.len() > 43 {
            return Err(MultisigError::Shape(format!(
                "output[{i}] scriptPubKey length {} invalid",
                o.script_pubkey.len()
            )));
        }
        total_out = total_out
            .checked_add(v)
            .ok_or_else(|| MultisigError::Shape("output value sum overflow".into()))?;
    }
    if total_out >= funding_amount {
        return Err(MultisigError::Shape(format!(
            "output sum {total_out} sat must be strictly less than funding_amount {funding_amount} sat (positive fee required)"
        )));
    }
    Ok(())
}
