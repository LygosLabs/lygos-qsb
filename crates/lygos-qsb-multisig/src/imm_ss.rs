//! Zero-Wait `ImmSS-2of3` (`2 Phones + Stateless Pi-Zero SeedSigner`) with ALL `H1`–`H5` &
//! `G1`–`G4` Security Hardening Built In.
//!
//! Architecture (`Hub-CMSV + Post-ENDIF OP_CODESEPARATOR`, ZERO 30-day CSV wait — 2-of-3 ECDSA
//! forever!, exact Dual-52 `D_6 = 372 B / D_9 = 308 B`, `dz = 0`, zero RIPEMD-160):
//!
//! ```text
//! OP_IF
//!     <N_hot × 32 B C_Hot (Hardened 2PC-GC Circuit B + H1)>
//! OP_ELSE
//!     <pad_cold × OP_0>
//!     <N_cold × 32 B C_Cold (Stateless SeedSigner Zero-MPC)>
//! OP_ENDIF
//! OP_CODESEPARATOR                      <-- Strips C_Hot/C_Cold from ALL D_0..D_9!
//! <Shared H = 9, g = 5 ThreeLastPlain OP_HASH256 / OP_SHA256 body>
//! <Star Gates D_0..D_8 (D = [58, 59×5, 58, 59×2], dz = 0, Dual-52 D_6 = 372 B / D_9 = 308 B)>
//! OP_CODESEPARATOR                      <-- Hub D_9 = 308 B (mod 64 = 52)
//! OP_15 OP_CHECKMULTISIGVERIFY
//! OP_CHECKSIGVERIFY OP_CHECKSIGVERIFY OP_CHECKSIGVERIFY
//! OP_2 <pk_Hot1> <pk_Hot2> <pk_Cold> OP_3 OP_CHECKMULTISIGVERIFY   <-- Hub-CMSV (2-of-3 forever!)
//! <41 B truthy pad>
//! ```
//!
//! Because `OP_CODESEPARATOR` sits right after `OP_ENDIF` and `OP_2 <pks> OP_3 CMSV` sits in the
//! Hub, a **100% stateless Pi-Zero SeedSigner** verifies & signs `Hot1+Cold` or `Hot2+Cold` spends
//! from a single **`<= 253 B` V11-L static QR `SpendRequest`** without ever storing or receiving
//! `C_Hot`, returning an exact **`516 B` `SpendResponse`** in ~5–6 ms!

use std::collections::HashSet;

use bitcoin::absolute::LockTime;
use bitcoin::hashes::Hash;
use bitcoin::transaction::Version;
use bitcoin::{Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Txid, Witness};
use lygos_qsb::ec;
use lygos_qsb::predicate::{self, bounds, check_windows, R as PQSB_R};
use lygos_qsb::tx::{bip143_digest, p2wsh_script_pubkey, SIGHASH_ALL};
use lygos_qsb::u256::{N as SECP_N, U256};
use serde::{Deserialize, Serialize};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use crate::gc3pc::{dual_exec_2pc_mint, XorCellShare};
use crate::script_core::{
    arrangements_cap_h9, assemble_h9_witness, bip143_digests_h9, build_h9_script,
    build_post_endif_template, eval_h9_schedule, grind_h9_hi32, grind_h9_hi36,
    match_h9_tx_from_hi32, H9Schedule, H9Solution, H9SpendFound, HeaderPlacement, ScriptAudit,
    H9_GATES,
};
use crate::{
    compact_ecdsa_to_der_sighash, ct_eq, derive_ecdsa_keypair, extract_hi36_be, hash256_bytes,
    hmac_sha256, pack_hi36_slice, permute_aligned_cell_prefixes, reference_commitment_der60,
    reference_tag_der60, require_nonzero_seed, sha256_bytes, sha256_parts, sign_compact_ecdsa,
    unpack_hi36_slice, validate_aligned_cell_prefixes, validate_canonical_spend_tx,
    validate_compressed_pubkey, write_varint, MultisigError, WireReader,
};

/// Number of deferred tags in `ThreeLastPlainG5`.
pub const IMMSS_G_TAGS: usize = 5;
/// Trailing truthy push size aligning Hub-CMSV to exact Dual-52 (`D_6 = 372 B`, `D_9 = 308 B`).
pub const IMMSS_HUB_PAD_BYTES: usize = 41;
/// Hard cap for a single static V11-L QR `SpendRequest` (`253 B`, `G2`).
pub const MAX_SPEND_REQUEST_BYTES: usize = 253;
/// Exact fixed binary size of `SpendResponse` (`4 + 64 + 9*32 + 5*32 = 516 B`).
pub const SPEND_RESPONSE_BYTES: usize = 516;
/// Magic high-nibble for `SpendRequest` wire header.
const SPEND_REQ_MAGIC_MASK: u8 = 0xa0;

/// Zero-Wait `ImmSS-2of3` bank-split profiles (`N_hot + N_cold = 95`, exact Dual-52 `372 / 308`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ImmSsProfile {
    /// `(55, 40)`: Hot `μ=1` (`79 b`, `6.9 s` iPhone GPU); Cold `μ≤8` (`76 b`, `8.6 s` RTX 3080).
    Balanced,
    /// `(52, 43)`: Hot `μ=1` (`79 b`, `14.4 s` iPhone GPU); Cold `μ≤4` (`77 b`, `4.9 s` RTX 3080).
    FastCold,
    /// `(48, 47)`: Both Hot (`μ≤4`) and Cold (`μ≤4`) phone-feasible, zero cloud!
    PhoneOnly,
    /// Fast test profile with identical `(55, 40)` Hub-CMSV + Post-ENDIF geometry (`D = [58, 59×8]`).
    #[cfg(test)]
    TestBalanced,
}

impl ImmSsProfile {
    pub const PRODUCTION: [Self; 3] = [Self::Balanced, Self::FastCold, Self::PhoneOnly];

    pub const fn id(self) -> &'static str {
        match self {
            Self::Balanced => "imm-ss-2of3-balanced-55-40",
            Self::FastCold => "imm-ss-2of3-fast-cold-52-43",
            Self::PhoneOnly => "imm-ss-2of3-phone-only-48-47",
            #[cfg(test)]
            Self::TestBalanced => "test-imm-ss-2of3-balanced-55-40",
        }
    }

    pub const fn to_u8(self) -> u8 {
        match self {
            Self::Balanced => 0,
            Self::FastCold => 1,
            Self::PhoneOnly => 2,
            #[cfg(test)]
            Self::TestBalanced => 3,
        }
    }

    pub fn from_u8(v: u8) -> Result<Self, MultisigError> {
        match v {
            0 => Ok(Self::Balanced),
            1 => Ok(Self::FastCold),
            2 => Ok(Self::PhoneOnly),
            #[cfg(test)]
            3 => Ok(Self::TestBalanced),
            _ => Err(MultisigError::Wire(format!("unknown ImmSsProfile {v}"))),
        }
    }

    pub const fn n_hot(self) -> usize {
        match self {
            Self::Balanced => 55,
            Self::FastCold => 52,
            Self::PhoneOnly => 48,
            #[cfg(test)]
            Self::TestBalanced => 55,
        }
    }

    pub const fn n_cold(self) -> usize {
        match self {
            Self::Balanced => 40,
            Self::FastCold => 43,
            Self::PhoneOnly => 47,
            #[cfg(test)]
            Self::TestBalanced => 40,
        }
    }

    pub const fn gate_limits(self) -> [u8; H9_GATES] {
        match self {
            Self::Balanced | Self::FastCold | Self::PhoneOnly => {
                [58, 59, 59, 59, 59, 59, 58, 59, 59]
            }
            #[cfg(test)]
            Self::TestBalanced => [58, 59, 59, 59, 59, 59, 59, 59, 59],
        }
    }

    pub const fn hot_max_mu(self) -> u32 {
        match self {
            Self::Balanced | Self::FastCold => 1,
            Self::PhoneOnly => 4,
            #[cfg(test)]
            Self::TestBalanced => 1,
        }
    }

    pub const fn cold_max_mu(self) -> u32 {
        match self {
            Self::Balanced => 8,
            Self::FastCold | Self::PhoneOnly => 4,
            #[cfg(test)]
            Self::TestBalanced => 8,
        }
    }

    pub const fn tight_gate(self) -> usize {
        match self {
            Self::Balanced | Self::FastCold | Self::PhoneOnly => 6,
            #[cfg(test)]
            Self::TestBalanced => 0,
        }
    }

    pub const fn second_gate(self) -> Option<usize> {
        match self {
            Self::Balanced | Self::FastCold | Self::PhoneOnly => Some(0),
            #[cfg(test)]
            Self::TestBalanced => None,
        }
    }
}

/// Compute `SHA256(C_Hot[0] || ... || C_Hot[n_hot - 1])` bound into `enrollment_mac`.
pub fn sha256_coms_hot(coms_hot: &[[u8; 32]]) -> [u8; 32] {
    use bitcoin::hashes::{sha256, Hash, HashEngine};
    let mut eng = sha256::HashEngine::default();
    for c in coms_hot {
        eng.input(c);
    }
    sha256::Hash::from_engine(eng).to_byte_array()
}

// ================================================================================================
// Cold Scalar Derivation (Deterministic, Fast on Pi Zero)
// ================================================================================================

fn div_small(x: &U256, d: u64) -> U256 {
    let mut q = [0u64; 4];
    let mut rem = 0u128;
    for i in (0..4).rev() {
        let cur = (rem << 64) | u128::from(x.0[i]);
        q[i] = (cur / u128::from(d)) as u64;
        rem = cur % u128::from(d);
    }
    U256(q)
}

fn mul_small(x: &U256, k: u64) -> U256 {
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    for (slot, &limb) in out.iter_mut().zip(x.0.iter()) {
        let cur = u128::from(limb) * u128::from(k) + carry;
        *slot = (cur & u128::from(u64::MAX)) as u64;
        carry = cur >> 64;
    }
    U256(out)
}

/// Compute the Fisher-Yates shuffled cell assignment of length `n_cold` for `(cold_seed, vault_idx, profile)`.
fn cold_cell_permutation(
    cold_seed: &[u8; 32],
    vault_idx: u32,
    profile: ImmSsProfile,
) -> Vec<usize> {
    let n = profile.n_cold();
    let dom = format!("lqsb/imm-ss/{}/cold/perm/{vault_idx}", profile.id());
    let mut cells: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        let h = Zeroizing::new(sha256_parts(&[
            cold_seed,
            dom.as_bytes(),
            &(i as u64).to_le_bytes(),
        ]));
        let mut r_b = [0u8; 8];
        r_b.copy_from_slice(&h[..8]);
        let r = (u64::from_le_bytes(r_b) % (i as u64 + 1)) as usize;
        cells.swap(i, r);
    }
    cells
}

/// Derive a SINGLE Cold scalar at index `idx` on-the-fly (`O(1)` SHA-256 call — ~0.1 ms on Pi Zero!).
fn derive_cold_scalar_at(
    cold_seed: &[u8; 32],
    vault_idx: u32,
    profile: ImmSsProfile,
    cells: &[usize],
    idx: usize,
) -> Result<Zeroizing<U256>, MultisigError> {
    let n = profile.n_cold();
    let cell = *cells
        .get(idx)
        .ok_or_else(|| MultisigError::Range("cold scalar index out of bounds".into()))?;
    let (_, l_max) = bounds(59)?;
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
    let sb = spread.bits();
    let shift = 256u32.saturating_sub(sb.saturating_sub(1));

    let dom = format!("lqsb/imm-ss/{}/cold/scalar/{vault_idx}", profile.id());
    let h = Zeroizing::new(sha256_parts(&[
        cold_seed,
        dom.as_bytes(),
        &(idx as u64).to_le_bytes(),
    ]));
    let off = U256::from_be_bytes(&h).shr(shift);
    Ok(Zeroizing::new(
        lo.overflowing_add(&mul_small(&width, cell as u64))
            .0
            .overflowing_add(&off)
            .0,
    ))
}

fn derive_all_cold_scalars(
    cold_seed: &[u8; 32],
    vault_idx: u32,
    profile: ImmSsProfile,
) -> Result<Zeroizing<Vec<U256>>, MultisigError> {
    require_nonzero_seed(cold_seed, "cold_seed")?;
    let cells = cold_cell_permutation(cold_seed, vault_idx, profile);
    let mut out = Zeroizing::new(Vec::with_capacity(profile.n_cold()));
    for i in 0..profile.n_cold() {
        out.push(*derive_cold_scalar_at(
            cold_seed, vault_idx, profile, &cells, i,
        )?);
    }
    check_windows(&out, 59)?;
    Ok(out)
}

// ================================================================================================
// Public `ImmSS-2of3` Vault Descriptor (`Hub-CMSV + Post-ENDIF OP_CODESEPARATOR`)
// ================================================================================================

/// Compiled & audited `ImmSS-2of3` vault public descriptor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImmSsVaultPublic {
    pub profile: ImmSsProfile,
    pub vault_idx: u32,
    pub pk_hot1: [u8; 33],
    pub pk_hot2: [u8; 33],
    pub pk_cold: [u8; 33],
    pub coms_hot: Vec<[u8; 32]>,
    pub coms_cold: Vec<[u8; 32]>,
    pub script: Vec<u8>,
    pub code_offsets: [usize; H9_GATES + 1],
    pub audit: ScriptAudit,
}

impl ImmSsVaultPublic {
    /// Compile and audit the `ImmSS-2of3` Hub-CMSV + Post-ENDIF `OP_CODESEPARATOR` witnessScript.
    ///
    /// Enforces `<= 3,600 B`, `<= 201` consensus ops, `dz = 0`, zero RIPEMD-160, and exact
    /// Dual-52 alignment (`D_6 = 372 B`, `D_9 = 308 B`)!
    pub fn build(
        profile: ImmSsProfile,
        vault_idx: u32,
        pk_hot1: [u8; 33],
        pk_hot2: [u8; 33],
        pk_cold: [u8; 33],
        coms_hot: Vec<[u8; 32]>,
        coms_cold: Vec<[u8; 32]>,
    ) -> Result<Self, MultisigError> {
        if coms_hot.len() != profile.n_hot() || coms_cold.len() != profile.n_cold() {
            return Err(MultisigError::Setup(format!(
                "{} expected ({}, {}) commitments, got ({}, {})",
                profile.id(),
                profile.n_hot(),
                profile.n_cold(),
                coms_hot.len(),
                coms_cold.len()
            )));
        }
        let pks = [pk_hot1, pk_hot2, pk_cold];
        let built = build_h9_script(
            2,
            &pks,
            &coms_hot,
            Some(&coms_cold),
            H9Schedule::ThreeLastPlainG5,
            HeaderPlacement::HubPostEndif,
            profile.gate_limits(),
            IMMSS_HUB_PAD_BYTES,
        )?;
        // Enforce exact Dual-52 `D_6 = 372 B / D_9 = 308 B` alignment!
        if built.audit.d_pre_lens[6] != 372 || built.audit.d_pre_lens[9] != 308 {
            return Err(MultisigError::Setup(format!(
                "ImmSS Dual-52 alignment failed: D_6={} B (exp 372), D_9={} B (exp 308)",
                built.audit.d_pre_lens[6], built.audit.d_pre_lens[9]
            )));
        }
        Ok(Self {
            profile,
            vault_idx,
            pk_hot1,
            pk_hot2,
            pk_cold,
            coms_hot,
            coms_cold,
            script: built.script,
            code_offsets: built.code_offsets,
            audit: built.audit,
        })
    }

    /// Re-verify script integrity against `(profile, pks, coms_hot, coms_cold)` (`H2`).
    pub fn validate(&self) -> Result<(), MultisigError> {
        let rebuilt = Self::build(
            self.profile,
            self.vault_idx,
            self.pk_hot1,
            self.pk_hot2,
            self.pk_cold,
            self.coms_hot.clone(),
            self.coms_cold.clone(),
        )?;
        if rebuilt.script != self.script || rebuilt.code_offsets != self.code_offsets {
            return Err(MultisigError::Setup(
                "ImmSsVaultPublic script or code_offsets tampered".into(),
            ));
        }
        Ok(())
    }

    pub fn script_pubkey(&self) -> Vec<u8> {
        p2wsh_script_pubkey(&self.script)
    }

    pub fn sha256_c_hot(&self) -> [u8; 32] {
        sha256_coms_hot(&self.coms_hot)
    }
}

// ================================================================================================
// Hot Signers (`Hot1` & `Hot2`) with `H1`, `H2`, `H3`, `H4`, `H5`, `G1`–`G4` Hardening
// ================================================================================================

/// Which of the two hot phone signers (`Hot1` or `Hot2`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HotPartyId {
    Hot1 = 0,
    Hot2 = 1,
}

/// Hardened hot-phone party holding ONLY its aligned-cell XOR shares (never combined `s_i`),
/// its authenticated `combined_hi32` installed strictly from verified `H1` 2PC-GC output, and
/// a single-use burn guard (`H2`).
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct HotParty {
    #[zeroize(skip)]
    profile: ImmSsProfile,
    #[zeroize(skip)]
    vault_idx: u32,
    #[zeroize(skip)]
    party_id: HotPartyId,
    owner_sk: [u8; 32],
    #[zeroize(skip)]
    owner_pk: [u8; 33],
    #[zeroize(skip)]
    prefixes: Vec<u16>,
    shares: Vec<XorCellShare>,
    /// Strictly installed ONLY from `H1`-authenticated Dual-Execution 2PC-GC outputs!
    #[zeroize(skip)]
    combined_hi32: Option<Vec<u32>>,
    /// `H2` single-use burn guard: once opened for `txid`, refuses any different `txid`!
    #[zeroize(skip)]
    burned_spend_txid: Option<Txid>,
}

impl std::fmt::Debug for HotParty {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HotParty")
            .field("profile", &self.profile)
            .field("vault_idx", &self.vault_idx)
            .field("party_id", &self.party_id)
            .field("has_authenticated_hi32", &self.combined_hi32.is_some())
            .field("burned", &self.burned_spend_txid.is_some())
            .finish_non_exhaustive()
    }
}

/// Compact `1-RT` Hot spend opening (`ZeroizeOnDrop`).
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct HotSpendOpening {
    #[zeroize(skip)]
    pub party_id: HotPartyId,
    pub compact_ecdsa_sig: [u8; 64],
    pub gate_shares: Vec<XorCellShare>,
    pub tag_shares: Vec<XorCellShare>,
}

impl std::fmt::Debug for HotSpendOpening {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HotSpendOpening")
            .field("party_id", &self.party_id)
            .finish_non_exhaustive()
    }
}

impl HotParty {
    /// Generate a hot party's keys and aligned-cell XOR shares (`H3`: rejects zero seeds!).
    pub fn generate(
        profile: ImmSsProfile,
        vault_idx: u32,
        party_id: HotPartyId,
        party_seed: &[u8; 32],
        prefix_joint_seed: &[u8; 32],
    ) -> Result<Self, MultisigError> {
        require_nonzero_seed(party_seed, "hot_party_seed")?;
        require_nonzero_seed(prefix_joint_seed, "prefix_joint_seed")?;
        let prefixes = permute_aligned_cell_prefixes(profile.n_hot(), prefix_joint_seed)?;
        let role_tag = match party_id {
            HotPartyId::Hot1 => "hot1",
            HotPartyId::Hot2 => "hot2",
        };
        let owner_dom = format!("lqsb/imm-ss/{}/{role_tag}/owner/{vault_idx}", profile.id());
        let (sk, pk) = derive_ecdsa_keypair(party_seed, owner_dom.as_bytes())?;
        let share_dom = format!("lqsb/imm-ss/{}/{role_tag}/xor/{vault_idx}", profile.id());
        let shares = XorCellShare::derive_batch(party_seed, share_dom.as_bytes(), &prefixes)?;
        Ok(Self {
            profile,
            vault_idx,
            party_id,
            owner_sk: *sk,
            owner_pk: pk,
            prefixes,
            shares,
            combined_hi32: None,
            burned_spend_txid: None,
        })
    }

    pub const fn owner_pubkey(&self) -> &[u8; 33] {
        &self.owner_pk
    }

    pub fn shares(&self) -> &[XorCellShare] {
        &self.shares
    }

    pub fn prefixes(&self) -> &[u16] {
        &self.prefixes
    }

    pub fn combined_hi32(&self) -> Option<&[u32]> {
        self.combined_hi32.as_deref()
    }

    pub const fn burned_spend_txid(&self) -> Option<Txid> {
        self.burned_spend_txid
    }

    /// Install `H1`-authenticated `combined_hi32` validated against our aligned cell prefixes (`G4`).
    pub fn install_authenticated_hi32(
        &mut self,
        combined_hi32: Vec<u32>,
    ) -> Result<(), MultisigError> {
        let n_hot = self.profile.n_hot();
        if combined_hi32.len() != n_hot || self.prefixes.len() != n_hot {
            return Err(MultisigError::Setup(format!(
                "combined_hi32 length {} != expected {n_hot}",
                combined_hi32.len()
            )));
        }
        validate_aligned_cell_prefixes(&self.prefixes)?;
        let mut seen = HashSet::with_capacity(n_hot);
        for (i, (&h, &pfx)) in combined_hi32.iter().zip(self.prefixes.iter()).enumerate() {
            if ((h >> 16) as u16) != pfx {
                return Err(MultisigError::Auth(format!(
                    "combined_hi32[{i}] top16 mismatch aligned prefix {pfx:#06x}"
                )));
            }
            if !seen.insert(h) {
                return Err(MultisigError::Auth("duplicate combined_hi32 entry".into()));
            }
        }
        self.combined_hi32 = Some(combined_hi32);
        Ok(())
    }

    /// Sign ONLY `D_9` (Hub-CMSV) to co-sign an **`OP_ELSE` `Hot + SeedSigner`** Cold spend!
    /// (Never touches Hot XOR shares, enforces single-use burn guard + canonical tx!)
    pub fn cosign_cold_spend(
        &mut self,
        public: &ImmSsVaultPublic,
        tx: &Transaction,
        input_idx: usize,
        funding_amount: u64,
    ) -> Result<[u8; 64], MultisigError> {
        public.validate()?;
        validate_canonical_spend_tx(tx, input_idx, funding_amount)?;
        let exp_pk = match self.party_id {
            HotPartyId::Hot1 => public.pk_hot1,
            HotPartyId::Hot2 => public.pk_hot2,
        };
        if exp_pk != self.owner_pk {
            return Err(MultisigError::Setup("HotParty pubkey mismatch".into()));
        }
        let txid = tx.compute_txid();
        if let Some(prev) = self.burned_spend_txid {
            if prev != txid {
                return Err(MultisigError::VaultAlreadySpent(format!(
                    "{:?} already burned vault {} for txid {prev}",
                    self.party_id, self.vault_idx
                )));
            }
        }
        self.burned_spend_txid = Some(txid);

        let d9 = bip143_digest(
            tx,
            input_idx,
            &public.script[public.code_offsets[H9_GATES]..],
            funding_amount,
            u32::from(SIGHASH_ALL),
        )?;
        sign_compact_ecdsa(&self.owner_sk, &d9)
    }

    /// Hardened `1-RT` Hot Spend Opening (`H1`, `H2`, `H4`):
    /// - Re-validates `public` (`H2` commitment & script verification)
    /// - Enforces canonical tx (`H2`)
    /// - Enforces single-use burn/spent-txid guard (`H2`: rejects any second distinct `txid`!)
    /// - Independently matches all `9` star gates + `5` tags + `μ ≤ hot_max_mu` against
    ///   `H1`-authenticated `combined_hi32` using safe `hi32_safe_bounds` (`H4`)
    /// - Signs Hub **`D_9`** and opens ONLY those `14` verified XOR shares!
    pub fn open_for_spend(
        &mut self,
        public: &ImmSsVaultPublic,
        tx: &Transaction,
        input_idx: usize,
        funding_amount: u64,
    ) -> Result<HotSpendOpening, MultisigError> {
        if public.profile != self.profile || public.vault_idx != self.vault_idx {
            return Err(MultisigError::Setup("HotParty vault mismatch".into()));
        }
        let exp_pk = match self.party_id {
            HotPartyId::Hot1 => public.pk_hot1,
            HotPartyId::Hot2 => public.pk_hot2,
        };
        if exp_pk != self.owner_pk {
            return Err(MultisigError::Setup("HotParty pubkey mismatch".into()));
        }
        // `H2`: commitment/script verification + canonical tx validation!
        public.validate()?;
        validate_canonical_spend_tx(tx, input_idx, funding_amount)?;

        // `H1`: refuse to open unless authenticated `combined_hi32` was installed from verified 2PC!
        let combined_hi32 = self.combined_hi32.as_deref().ok_or_else(|| {
            MultisigError::Auth(
                "HotParty missing H1-authenticated combined_hi32; complete verified 2PC mint first"
                    .into(),
            )
        })?;

        let sol = match_h9_tx_from_hi32(
            &public.script,
            &public.code_offsets,
            H9Schedule::ThreeLastPlainG5,
            self.profile.n_hot(),
            self.profile.gate_limits(),
            self.profile.hot_max_mu(),
            combined_hi32,
            tx,
            input_idx,
            funding_amount,
        )?
        .ok_or_else(|| {
            MultisigError::Solution(
                "tx failed independent Hot PQSB verification; refusing to release shares".into(),
            )
        })?;

        // `H2`: single-use burn/spent-txid enforcement!
        let txid = tx.compute_txid();
        if let Some(prev) = self.burned_spend_txid {
            if prev != txid {
                return Err(MultisigError::VaultAlreadySpent(format!(
                    "{:?} already burned vault {} for txid {prev}; refusing second spend {txid}",
                    self.party_id, self.vault_idx
                )));
            }
        }
        self.burned_spend_txid = Some(txid);

        // Hub-CMSV signs `D_9` (after the final `OP_CODESEPARATOR`)!
        let d9 = bip143_digest(
            tx,
            input_idx,
            &public.script[public.code_offsets[H9_GATES]..],
            funding_amount,
            u32::from(SIGHASH_ALL),
        )?;
        let compact_ecdsa_sig = sign_compact_ecdsa(&self.owner_sk, &d9)?;

        let gate_shares: Vec<XorCellShare> = sol
            .entries
            .iter()
            .map(|&e| self.shares[e].clone())
            .collect();
        let tag_shares: Vec<XorCellShare> =
            sol.tags.iter().map(|&t| self.shares[t].clone()).collect();

        Ok(HotSpendOpening {
            party_id: self.party_id,
            compact_ecdsa_sig,
            gate_shares,
            tag_shares,
        })
    }
}

/// Complete hardened Dual-Execution `2PC-GC` minting for `Hot1` + `Hot2` (`H1` + `H3/G3` + `G1`–`G4`):
/// authenticates BOTH `coms_hot` AND `hi16_offsets` inside Circuit B (`272` outputs, `0` extra ANDs),
/// and installs the authenticated `combined_hi32` onto both `hot1` and `hot2`.
pub fn mint_imm_ss_hot_pool(
    hot1: &mut HotParty,
    hot2: &mut HotParty,
    session_id_12: &[u8; 32],
    session_id_21: &[u8; 32],
    seed_hot1: &[u8; 32],
    seed_hot2: &[u8; 32],
) -> Result<(Vec<[u8; 32]>, Vec<u32>), MultisigError> {
    if hot1.profile != hot2.profile || hot1.vault_idx != hot2.vault_idx {
        return Err(MultisigError::Setup("Hot1/Hot2 vault mismatch".into()));
    }
    if hot1.party_id != HotPartyId::Hot1 || hot2.party_id != HotPartyId::Hot2 {
        return Err(MultisigError::Setup(
            "mint_imm_ss_hot_pool requires (Hot1, Hot2) in order".into(),
        ));
    }
    if hot1.prefixes != hot2.prefixes {
        return Err(MultisigError::Setup("Hot1/Hot2 prefix mismatch".into()));
    }
    let dual = dual_exec_2pc_mint(
        &hot1.shares,
        &hot2.shares,
        session_id_12,
        session_id_21,
        seed_hot1,
        seed_hot2,
    )?;
    hot1.install_authenticated_hi32(dual.combined_hi32.clone())?;
    hot2.install_authenticated_hi32(dual.combined_hi32.clone())?;
    Ok((dual.commitments, dual.combined_hi32))
}

// ================================================================================================
// Stateless Pi-Zero SeedSigner Wire Protocol (Zero Grinding on Pi Zero!)
// ================================================================================================

/// Setup enrollment payload output by [`SeedSigner::enroll_vault`].
///
/// Carries the `16 B` `enrollment_mac = HMAC(cold_seed, vault_idx || n_hot || n_cold || pk_Hot1 ||
/// pk_Hot2 || SHA256(C_Hot))` so the SeedSigner remains **100% stateless** (zero flash storage!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SetupEnrollment {
    pub profile: ImmSsProfile,
    pub vault_idx: u32,
    pub pk_cold: [u8; 33],
    pub coms_cold: Vec<[u8; 32]>,
    /// Packed `hi36` targets of `C_Cold` (`180 B` for `N_cold = 40`) enabling phone/cloud Cold
    /// grinding with ZERO Cold opening secrets!
    pub packed_cold_hi36: Vec<u8>,
    pub enrollment_mac: [u8; 16],
}

/// Compact `<= 253 B` (single static V11-L QR!) spend request scanned by stateless SeedSigner.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpendRequest {
    pub profile: ImmSsProfile,
    pub vault_idx: u32,
    pub enrollment_mac: [u8; 16],
    pub pk_hot1: [u8; 33],
    pub pk_hot2: [u8; 33],
    pub sha256_c_hot: [u8; 32],
    pub prev_txid: [u8; 32],
    pub prev_vout: u32,
    pub funding_amount: u64,
    pub n_sequence: u32,
    pub n_locktime: u32,
    /// Packed `(entry << 1) | u8::from(sign < 0)` for all 9 gates (`9 B` total!).
    pub gate_hints: [u8; H9_GATES],
    pub outputs: Vec<(u64, Vec<u8>)>,
}

impl SpendRequest {
    /// Construct a `SpendRequest` from a ground Cold spend transaction + [`SetupEnrollment`].
    pub fn from_tx_and_solution(
        public: &ImmSsVaultPublic,
        enrollment: &SetupEnrollment,
        tx: &Transaction,
        input_idx: usize,
        funding_amount: u64,
        sol: &H9Solution,
    ) -> Result<Self, MultisigError> {
        validate_canonical_spend_tx(tx, input_idx, funding_amount)?;
        if tx.input.len() != 1 {
            return Err(MultisigError::Shape(
                "stateless SeedSigner SpendRequest supports single-input vault spends".into(),
            ));
        }
        let inp = &tx.input[input_idx];
        let mut gate_hints = [0u8; H9_GATES];
        for (g, hint) in gate_hints.iter_mut().enumerate() {
            let e = sol.entries[g];
            if e >= public.profile.n_cold() || e >= 128 {
                return Err(MultisigError::Range("cold gate entry out of range".into()));
            }
            let sgn_bit = u8::from(sol.signs[g] < 0);
            *hint = ((e as u8) << 1) | sgn_bit;
        }
        let outputs: Vec<(u64, Vec<u8>)> = tx
            .output
            .iter()
            .map(|o| (o.value.to_sat(), o.script_pubkey.as_bytes().to_vec()))
            .collect();
        let req = Self {
            profile: public.profile,
            vault_idx: public.vault_idx,
            enrollment_mac: enrollment.enrollment_mac,
            pk_hot1: public.pk_hot1,
            pk_hot2: public.pk_hot2,
            sha256_c_hot: public.sha256_c_hot(),
            prev_txid: inp.previous_output.txid.to_byte_array(),
            prev_vout: inp.previous_output.vout,
            funding_amount,
            n_sequence: inp.sequence.to_consensus_u32(),
            n_locktime: tx.lock_time.to_consensus_u32(),
            gate_hints,
            outputs,
        };
        let encoded = req.to_bytes()?;
        if encoded.len() > MAX_SPEND_REQUEST_BYTES {
            return Err(MultisigError::Wire(format!(
                "SpendRequest {} B exceeds V11-L QR cap {MAX_SPEND_REQUEST_BYTES} B",
                encoded.len()
            )));
        }
        Ok(req)
    }

    /// Reconstruct the exact Bitcoin `Transaction` represented by this `SpendRequest`.
    pub fn to_transaction(&self) -> Transaction {
        Transaction {
            version: Version::TWO,
            lock_time: LockTime::from_consensus(self.n_locktime),
            input: vec![TxIn {
                previous_output: OutPoint {
                    txid: Txid::from_byte_array(self.prev_txid),
                    vout: self.prev_vout,
                },
                script_sig: ScriptBuf::new(),
                sequence: Sequence(self.n_sequence),
                witness: Witness::new(),
            }],
            output: self
                .outputs
                .iter()
                .map(|(val, spk)| TxOut {
                    value: Amount::from_sat(*val),
                    script_pubkey: ScriptBuf::from_bytes(spk.clone()),
                })
                .collect(),
        }
    }

    /// Encode to compact binary (`<= 253 B` for 1- or 2-output spends = 1 static V11-L QR!).
    pub fn to_bytes(&self) -> Result<Vec<u8>, MultisigError> {
        if self.outputs.is_empty() || self.outputs.len() > 2 {
            return Err(MultisigError::Wire(
                "SpendRequest supports 1..=2 outputs in a single V11-L QR".into(),
            ));
        }
        let mut out = Vec::with_capacity(MAX_SPEND_REQUEST_BYTES);
        out.push(SPEND_REQ_MAGIC_MASK | (self.profile.to_u8() & 0x0f));
        out.extend_from_slice(&self.vault_idx.to_be_bytes());
        out.extend_from_slice(&self.enrollment_mac);
        out.extend_from_slice(&self.pk_hot1);
        out.extend_from_slice(&self.pk_hot2);
        out.extend_from_slice(&self.sha256_c_hot);
        out.extend_from_slice(&self.prev_txid);
        write_varint(&mut out, u64::from(self.prev_vout));
        out.extend_from_slice(&self.funding_amount.to_be_bytes());
        out.extend_from_slice(&self.n_sequence.to_be_bytes());
        out.extend_from_slice(&self.n_locktime.to_be_bytes());
        out.extend_from_slice(&self.gate_hints);
        out.push(self.outputs.len() as u8);
        for (val, spk) in &self.outputs {
            if spk.is_empty() || spk.len() > 43 {
                return Err(MultisigError::Wire(
                    "invalid output scriptPubKey len".into(),
                ));
            }
            out.extend_from_slice(&val.to_be_bytes());
            out.push(spk.len() as u8);
            out.extend_from_slice(spk);
        }
        if out.len() > MAX_SPEND_REQUEST_BYTES {
            return Err(MultisigError::Wire(format!(
                "SpendRequest {} B exceeds cap {MAX_SPEND_REQUEST_BYTES} B",
                out.len()
            )));
        }
        Ok(out)
    }

    /// Bounded wire deserialization (`G2`: strict `<= 253 B` cap!).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MultisigError> {
        let mut r = WireReader::new(bytes, MAX_SPEND_REQUEST_BYTES)?;
        let hdr = r.read_u8()?;
        if (hdr & 0xf0) != SPEND_REQ_MAGIC_MASK {
            return Err(MultisigError::Wire("invalid SpendRequest magic".into()));
        }
        let profile = ImmSsProfile::from_u8(hdr & 0x0f)?;
        let vault_idx = r.read_u32_be()?;
        let enrollment_mac = r.read_exact::<16>()?;
        let pk_hot1 = r.read_exact::<33>()?;
        let pk_hot2 = r.read_exact::<33>()?;
        let sha256_c_hot = r.read_exact::<32>()?;
        let prev_txid = r.read_exact::<32>()?;
        let prev_vout = u32::try_from(r.read_varint()?)
            .map_err(|_| MultisigError::Wire("prev_vout overflow".into()))?;
        let funding_amount = r.read_u64_be()?;
        let n_sequence = r.read_u32_be()?;
        let n_locktime = r.read_u32_be()?;
        let gate_hints = r.read_exact::<H9_GATES>()?;
        let n_out = usize::from(r.read_u8()?);
        if !(1..=2).contains(&n_out) {
            return Err(MultisigError::Wire(format!(
                "SpendRequest output count {n_out} outside 1..=2"
            )));
        }
        let mut outputs = Vec::with_capacity(n_out);
        for _ in 0..n_out {
            let val = r.read_u64_be()?;
            let spk_len = usize::from(r.read_u8()?);
            if spk_len == 0 || spk_len > 43 {
                return Err(MultisigError::Wire("invalid output spk_len".into()));
            }
            let spk = r.read_bytes_capped(spk_len, 43)?;
            outputs.push((val, spk));
        }
        r.finish()?;
        Ok(Self {
            profile,
            vault_idx,
            enrollment_mac,
            pk_hot1,
            pk_hot2,
            sha256_c_hot,
            prev_txid,
            prev_vout,
            funding_amount,
            n_sequence,
            n_locktime,
            gate_hints,
            outputs,
        })
    }
}

/// Exact **`516 B`** response QR returned by [`SeedSigner::sign_request`] (`ZeroizeOnDrop`).
///
/// Contains ONLY the `9` chosen Cold gate scalars (`9 × 32 B = 288 B`), `5` deferred Cold tag
/// hashes (`5 × 32 B = 160 B`, never exposing the tag scalars!), `1` compact `64 B` ECDSA sig on
/// Hub `D_9`, and `4 B` `vault_idx` (`4 + 64 + 288 + 160 = 516 B`!).
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct SpendResponse {
    #[zeroize(skip)]
    pub vault_idx: u32,
    pub compact_ecdsa_sig: [u8; 64],
    pub gate_scalars_be: [[u8; 32]; H9_GATES],
    pub tag_hashes: [[u8; 32]; IMMSS_G_TAGS],
}

impl std::fmt::Debug for SpendResponse {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SpendResponse")
            .field("vault_idx", &self.vault_idx)
            .finish_non_exhaustive()
    }
}

impl SpendResponse {
    /// Serialize to exact **`516 B`** binary wire payload.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(SPEND_RESPONSE_BYTES);
        out.extend_from_slice(&self.vault_idx.to_be_bytes());
        out.extend_from_slice(&self.compact_ecdsa_sig);
        for s in &self.gate_scalars_be {
            out.extend_from_slice(s);
        }
        for t in &self.tag_hashes {
            out.extend_from_slice(t);
        }
        debug_assert_eq!(out.len(), SPEND_RESPONSE_BYTES);
        out
    }

    /// Bounded wire deserialization (`G2`: exact `516 B`!).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MultisigError> {
        let mut r = WireReader::new(bytes, SPEND_RESPONSE_BYTES)?;
        let vault_idx = r.read_u32_be()?;
        let compact_ecdsa_sig = r.read_exact::<64>()?;
        let mut gate_scalars_be = [[0u8; 32]; H9_GATES];
        for s in &mut gate_scalars_be {
            *s = r.read_exact::<32>()?;
        }
        let mut tag_hashes = [[0u8; 32]; IMMSS_G_TAGS];
        for t in &mut tag_hashes {
            *t = r.read_exact::<32>()?;
        }
        r.finish()?;
        Ok(Self {
            vault_idx,
            compact_ecdsa_sig,
            gate_scalars_be,
            tag_hashes,
        })
    }
}

/// 100% Stateless Pi-Zero Air-Gapped SeedSigner (`ZeroizeOnDrop`, holds ONLY `cold_seed`).
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct SeedSigner {
    cold_seed: [u8; 32],
}

impl std::fmt::Debug for SeedSigner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("SeedSigner(<redacted>)")
    }
}

impl SeedSigner {
    /// Initialize a stateless SeedSigner from a non-zero 32-byte cold seed (`H3`).
    pub fn new(cold_seed: [u8; 32]) -> Result<Self, MultisigError> {
        require_nonzero_seed(&cold_seed, "cold_seed")?;
        Ok(Self { cold_seed })
    }

    fn compute_enrollment_mac(
        &self,
        vault_idx: u32,
        profile: ImmSsProfile,
        pk_hot1: &[u8; 33],
        pk_hot2: &[u8; 33],
        sha256_c_hot: &[u8; 32],
    ) -> [u8; 16] {
        let full = hmac_sha256(
            &self.cold_seed,
            &[
                b"lqsb/imm-ss/enroll/v1",
                &vault_idx.to_be_bytes(),
                &(profile.n_hot() as u16).to_be_bytes(),
                &(profile.n_cold() as u16).to_be_bytes(),
                pk_hot1,
                pk_hot2,
                sha256_c_hot,
            ],
        );
        let mut mac = [0u8; 16];
        mac.copy_from_slice(&full[..16]);
        mac
    }

    fn derive_cold_ecdsa(
        &self,
        vault_idx: u32,
        profile: ImmSsProfile,
    ) -> Result<(Zeroizing<[u8; 32]>, [u8; 33]), MultisigError> {
        let dom = format!("lqsb/imm-ss/{}/cold/owner/{vault_idx}", profile.id());
        derive_ecdsa_keypair(&self.cold_seed, dom.as_bytes())
    }

    /// Setup enrollment: non-interactively derives `pk_cold`, `coms_cold`, `packed_cold_hi36`,
    /// and the `16 B` stateless `enrollment_mac` (ZERO MPC, ZERO flash storage!).
    pub fn enroll_vault(
        &self,
        vault_idx: u32,
        profile: ImmSsProfile,
        pk_hot1: &[u8; 33],
        pk_hot2: &[u8; 33],
        sha256_c_hot: &[u8; 32],
    ) -> Result<SetupEnrollment, MultisigError> {
        validate_compressed_pubkey(pk_hot1, "pk_hot1")?;
        validate_compressed_pubkey(pk_hot2, "pk_hot2")?;
        if pk_hot1 == pk_hot2 {
            return Err(MultisigError::Setup(
                "pk_hot1 and pk_hot2 must be distinct".into(),
            ));
        }
        let (_sk_cold, pk_cold) = self.derive_cold_ecdsa(vault_idx, profile)?;
        if pk_cold == *pk_hot1 || pk_cold == *pk_hot2 {
            return Err(MultisigError::Setup("cold pubkey collides with hot".into()));
        }
        let scalars = derive_all_cold_scalars(&self.cold_seed, vault_idx, profile)?;
        let mut coms_cold = Vec::with_capacity(profile.n_cold());
        let mut hi36 = Vec::with_capacity(profile.n_cold());
        for s in scalars.iter() {
            let mut sig = Zeroizing::new([0u8; ec::DER_MAX]);
            let len = ec::der_into(&PQSB_R, s, SIGHASH_ALL, &mut sig);
            coms_cold.push(hash256_bytes(&sig[..len]));
            let s_be = Zeroizing::new(s.to_be_bytes());
            hi36.push(extract_hi36_be(&s_be));
        }
        let packed_cold_hi36 = pack_hi36_slice(&hi36)?;
        let enrollment_mac =
            self.compute_enrollment_mac(vault_idx, profile, pk_hot1, pk_hot2, sha256_c_hot);
        Ok(SetupEnrollment {
            profile,
            vault_idx,
            pk_cold,
            coms_cold,
            packed_cold_hi36,
            enrollment_mac,
        })
    }

    /// Stateless Cold signing (`~5–6 ms` on Pi Zero, `< 0.15 ms` on x86_64):
    /// - Verifies `enrollment_mac` in constant time
    /// - Rebuilds the deterministic post-ENDIF script template (ZERO `C_Hot` / `C_Cold`!)
    /// - Computes `D_0..D_9`, derives ONLY the `9` chosen gate scalars & `5` tag scalars
    /// - Verifies ALL `9` gate predicates (`sign_of`), `ThreeLastPlainG5`, & `μ ≤ cold_max_mu`
    /// - Signs Hub `D_9` and returns exact **`516 B`** [`SpendResponse`]!
    pub fn sign_request(&self, req: &SpendRequest) -> Result<SpendResponse, MultisigError> {
        validate_compressed_pubkey(&req.pk_hot1, "req.pk_hot1")?;
        validate_compressed_pubkey(&req.pk_hot2, "req.pk_hot2")?;
        let exp_mac = self.compute_enrollment_mac(
            req.vault_idx,
            req.profile,
            &req.pk_hot1,
            &req.pk_hot2,
            &req.sha256_c_hot,
        );
        if !ct_eq(&exp_mac, &req.enrollment_mac) {
            return Err(MultisigError::Auth(
                "SeedSigner enrollment_mac verification failed".into(),
            ));
        }

        let tx = req.to_transaction();
        validate_canonical_spend_tx(&tx, 0, req.funding_amount)?;

        let (sk_cold, pk_cold) = self.derive_cold_ecdsa(req.vault_idx, req.profile)?;
        let limits = req.profile.gate_limits();
        let n_hot = req.profile.n_hot();
        let n_cold = req.profile.n_cold();

        // Decode & validate distinct gate hints.
        let mut entries = [0usize; H9_GATES];
        let mut signs = [0i8; H9_GATES];
        let mut seen = 0u128;
        for g in 0..H9_GATES {
            let h = req.gate_hints[g];
            let ent = usize::from(h >> 1);
            let sgn = if (h & 1) != 0 { -1i8 } else { 1i8 };
            if ent >= n_cold || ((seen >> ent) & 1) != 0 {
                return Err(MultisigError::Solution(format!(
                    "SeedSigner invalid or duplicate gate hint {g}"
                )));
            }
            seen |= 1u128 << ent;
            entries[g] = ent;
            signs[g] = sgn;
        }

        let (tags, _w_nums) = eval_h9_schedule(H9Schedule::ThreeLastPlainG5, n_hot, &entries)
            .ok_or_else(|| MultisigError::Solution("SeedSigner schedule eval failed".into()))?;
        if tags.len() != IMMSS_G_TAGS || tags.iter().any(|&t| t >= n_cold) {
            return Err(MultisigError::Solution(
                "SeedSigner derived tag out of Cold pool bounds".into(),
            ));
        }
        let mu = arrangements_cap_h9(
            H9Schedule::ThreeLastPlainG5,
            n_hot,
            &entries,
            &tags,
            req.profile.cold_max_mu() + 1,
        );
        if mu == 0 || mu > req.profile.cold_max_mu() {
            return Err(MultisigError::Solution(format!(
                "SeedSigner multiplicity mu={mu} exceeds {}",
                req.profile.cold_max_mu()
            )));
        }

        // Reconstruct ONLY the post-ENDIF script template (~350 B) — ZERO C_Hot / C_Cold needed!
        let (body, rel_offsets) = build_post_endif_template(
            2,
            &[req.pk_hot1, req.pk_hot2, pk_cold],
            n_hot,
            H9Schedule::ThreeLastPlainG5,
            limits,
            IMMSS_HUB_PAD_BYTES,
        )?;
        let digs = bip143_digests_h9(&body, &rel_offsets, &tx, 0, req.funding_amount)?;
        let z_hub = &digs[H9_GATES];

        // Derive ONLY the 9 chosen gate scalars + 5 chosen tag scalars on the fly!
        let cells = cold_cell_permutation(&self.cold_seed, req.vault_idx, req.profile);
        let mut gate_scalars_be = [[0u8; 32]; H9_GATES];
        for g in 0..H9_GATES {
            let s = derive_cold_scalar_at(
                &self.cold_seed,
                req.vault_idx,
                req.profile,
                &cells,
                entries[g],
            )?;
            let got_sgn = predicate::sign_of(z_hub, &digs[g], &s, limits[g])?;
            if got_sgn != signs[g] {
                return Err(MultisigError::Solution(format!(
                    "SeedSigner gate {g} predicate check failed (expected {}, got {got_sgn})",
                    signs[g]
                )));
            }
            gate_scalars_be[g] = s.to_be_bytes();
        }

        let mut tag_hashes = [[0u8; 32]; IMMSS_G_TAGS];
        for (dst, &tag_idx) in tag_hashes.iter_mut().zip(&tags) {
            let s = derive_cold_scalar_at(
                &self.cold_seed,
                req.vault_idx,
                req.profile,
                &cells,
                tag_idx,
            )?;
            let mut sig = Zeroizing::new([0u8; ec::DER_MAX]);
            let len = ec::der_into(&PQSB_R, &s, SIGHASH_ALL, &mut sig);
            *dst = sha256_bytes(&sig[..len]);
        }

        let compact_ecdsa_sig = sign_compact_ecdsa(&sk_cold, z_hub)?;

        Ok(SpendResponse {
            vault_idx: req.vault_idx,
            compact_ecdsa_sig,
            gate_scalars_be,
            tag_hashes,
        })
    }
}

// ================================================================================================
// Zero-Secret Grinding & 3-Quorum Spend Assembly (`Hot1+Hot2`, `Hot1+Cold`, `Hot2+Cold`)
// ================================================================================================

/// Grind an **`OP_IF` `Hot1 + Hot2`** spend using ONLY `H1`-authenticated `combined_hi32`.
#[allow(clippy::too_many_arguments)]
pub fn grind_imm_ss_hot(
    public: &ImmSsVaultPublic,
    combined_hi32: &[u32],
    base_tx: &Transaction,
    input_idx: usize,
    funding_amount: u64,
    search_seed: &[u8; 32],
    max_epochs: u64,
    tries_per_epoch: u64,
) -> Result<H9SpendFound, MultisigError> {
    grind_h9_hi32(
        &public.script,
        &public.code_offsets,
        H9Schedule::ThreeLastPlainG5,
        public.profile.n_hot(),
        public.profile.gate_limits(),
        public.profile.tight_gate(),
        public.profile.second_gate(),
        public.profile.hot_max_mu(),
        combined_hi32,
        base_tx,
        input_idx,
        funding_amount,
        search_seed,
        max_epochs,
        tries_per_epoch,
    )
}

/// Grind an **`OP_ELSE` `Hot + Cold` (SeedSigner)** spend on Phone/Cloud using ONLY
/// `enrollment.packed_cold_hi36` (ZERO Cold secrets, ZERO grinding on Pi Zero!).
#[allow(clippy::too_many_arguments)]
pub fn grind_imm_ss_cold(
    public: &ImmSsVaultPublic,
    enrollment: &SetupEnrollment,
    base_tx: &Transaction,
    input_idx: usize,
    funding_amount: u64,
    search_seed: &[u8; 32],
    max_epochs: u64,
    tries_per_epoch: u64,
) -> Result<H9SpendFound, MultisigError> {
    let cold_hi36 = unpack_hi36_slice(&enrollment.packed_cold_hi36, public.profile.n_cold())?;
    grind_h9_hi36(
        &public.script,
        &public.code_offsets,
        H9Schedule::ThreeLastPlainG5,
        public.profile.n_hot(),
        public.profile.gate_limits(),
        public.profile.tight_gate(),
        public.profile.second_gate(),
        public.profile.cold_max_mu(),
        &cold_hi36,
        base_tx,
        input_idx,
        funding_amount,
        search_seed,
        max_epochs,
        tries_per_epoch,
    )
}

/// Assemble and verify an **`OP_IF` `Hot1 + Hot2`** spend from both parties' `1-RT` openings.
pub fn assemble_imm_ss_hot_spend(
    public: &ImmSsVaultPublic,
    tx: &Transaction,
    input_idx: usize,
    funding_amount: u64,
    sol: &H9Solution,
    open1: &HotSpendOpening,
    open2: &HotSpendOpening,
) -> Result<Transaction, MultisigError> {
    if open1.party_id != HotPartyId::Hot1 || open2.party_id != HotPartyId::Hot2 {
        return Err(MultisigError::Shape(
            "expected (Hot1, Hot2) openings in order".into(),
        ));
    }
    if open1.gate_shares.len() != H9_GATES
        || open2.gate_shares.len() != H9_GATES
        || open1.tag_shares.len() != IMMSS_G_TAGS
        || open2.tag_shares.len() != IMMSS_G_TAGS
    {
        return Err(MultisigError::Shape(
            "invalid HotSpendOpening counts".into(),
        ));
    }
    public.validate()?;
    validate_canonical_spend_tx(tx, input_idx, funding_amount)?;

    let mut gate_scalars = Zeroizing::new([U256::ZERO; H9_GATES]);
    for g in 0..H9_GATES {
        let s_be = open1.gate_shares[g].combine_be(&open2.gate_shares[g])?;
        if reference_commitment_der60(&s_be)? != public.coms_hot[sol.entries[g]] {
            return Err(MultisigError::Auth(format!(
                "Hot gate {g} reconstructed scalar mismatch"
            )));
        }
        gate_scalars[g] = U256::from_be_bytes(&s_be);
    }

    let mut tag_hashes = Vec::with_capacity(IMMSS_G_TAGS);
    for j in 0..IMMSS_G_TAGS {
        let s_be = open1.tag_shares[j].combine_be(&open2.tag_shares[j])?;
        if reference_commitment_der60(&s_be)? != public.coms_hot[sol.tags[j]] {
            return Err(MultisigError::Auth(format!(
                "Hot tag {j} reconstructed scalar mismatch"
            )));
        }
        tag_hashes.push(reference_tag_der60(&s_be)?);
    }

    let sig1 = compact_ecdsa_to_der_sighash(&open1.compact_ecdsa_sig)?;
    let sig2 = compact_ecdsa_to_der_sighash(&open2.compact_ecdsa_sig)?;

    assemble_h9_witness(
        &public.script,
        &public.code_offsets,
        H9Schedule::ThreeLastPlainG5,
        HeaderPlacement::HubPostEndif,
        public.profile.n_hot(),
        public.profile.gate_limits(),
        public.profile.hot_max_mu(),
        &public.coms_hot,
        tx,
        input_idx,
        funding_amount,
        sol,
        &gate_scalars,
        &tag_hashes,
        &[sig1, sig2],
        Some(true),
    )
}

/// Assemble and verify an **`OP_ELSE` `Hot1 + Cold` OR `Hot2 + Cold`** spend (ZERO CSV wait!)
/// from `HotParty::cosign_cold_spend` + SeedSigner's `516 B` [`SpendResponse`].
pub fn assemble_imm_ss_cold_spend(
    public: &ImmSsVaultPublic,
    tx: &Transaction,
    input_idx: usize,
    funding_amount: u64,
    sol: &H9Solution,
    hot_compact_sig: &[u8; 64],
    cold_resp: &SpendResponse,
) -> Result<Transaction, MultisigError> {
    if cold_resp.vault_idx != public.vault_idx {
        return Err(MultisigError::Setup(
            "SpendResponse vault_idx mismatch".into(),
        ));
    }
    public.validate()?;
    validate_canonical_spend_tx(tx, input_idx, funding_amount)?;

    let mut gate_scalars = Zeroizing::new([U256::ZERO; H9_GATES]);
    for (dst, src) in gate_scalars.iter_mut().zip(&cold_resp.gate_scalars_be) {
        *dst = U256::from_be_bytes(src);
    }
    // Pubkey order in Hub-CMSV is `[pk_Hot1, pk_Hot2, pk_Cold]`, so Hot ALWAYS precedes Cold!
    let hot_der = compact_ecdsa_to_der_sighash(hot_compact_sig)?;
    let cold_der = compact_ecdsa_to_der_sighash(&cold_resp.compact_ecdsa_sig)?;

    assemble_h9_witness(
        &public.script,
        &public.code_offsets,
        H9Schedule::ThreeLastPlainG5,
        HeaderPlacement::HubPostEndif,
        public.profile.n_hot(),
        public.profile.gate_limits(),
        public.profile.cold_max_mu(),
        &public.coms_cold,
        tx,
        input_idx,
        funding_amount,
        sol,
        &gate_scalars,
        &cold_resp.tag_hashes,
        &[hot_der, cold_der],
        Some(false),
    )
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::gc3pc::{
        finalize_dual_exec_equality, ot_evaluator_respond, ot_garbler_init, run_2pc_direction,
        verify_2pc_eval_message, Gc2PcBatchMsg2, GcDirection, OtBaseQuery, OtCiphertexts,
        OtEvalResponse,
    };
    use crate::shamir_2of3::SpendOpeningQr;
    use crate::{hi32_safe_bounds, hi36_safe_bounds};
    use bitcoin::consensus::encode::serialize as btc_serialize;
    use lygos_qsb::interp::{verify_input, Flags};
    use std::time::Instant;

    fn p2wpkh_spk(tag: u8) -> ScriptBuf {
        let mut v = vec![0x00, 0x14];
        v.extend([tag; 20]);
        ScriptBuf::from_bytes(v)
    }

    fn core26_accept(tx: &Transaction, spk: &[u8], amount: u64, label: &str) {
        verify_input(tx, 0, spk, amount, Flags::STANDARD)
            .unwrap_or_else(|e| panic!("Flags::STANDARD rejected {label}: {e:?}"));
        let raw = btc_serialize(tx);
        bitcoinconsensus::verify_with_flags(
            spk,
            amount,
            &raw,
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .unwrap_or_else(|e| panic!("Bitcoin Core 26.0 rejected {label}: {e:?}"));
    }

    fn core26_reject(tx: &Transaction, spk: &[u8], amount: u64, label: &str) {
        assert!(
            verify_input(tx, 0, spk, amount, Flags::STANDARD).is_err(),
            "Flags::STANDARD unexpectedly accepted {label}"
        );
        let raw = btc_serialize(tx);
        assert!(
            bitcoinconsensus::verify_with_flags(
                spk,
                amount,
                &raw,
                None,
                0,
                bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
            )
            .is_err(),
            "Bitcoin Core 26.0 unexpectedly accepted {label}"
        );
    }

    #[test]
    fn audit_all_three_imm_ss_production_profiles_hub_cmsv_dual52() {
        let pfx_seed = [0x11u8; 32];
        let h1_seed = [0x21u8; 32];
        let h2_seed = [0x22u8; 32];
        let cold_seed = [0x33u8; 32];
        let ss = SeedSigner::new(cold_seed).unwrap();

        for profile in ImmSsProfile::PRODUCTION {
            let hot1 =
                HotParty::generate(profile, 0, HotPartyId::Hot1, &h1_seed, &pfx_seed).unwrap();
            let hot2 =
                HotParty::generate(profile, 0, HotPartyId::Hot2, &h2_seed, &pfx_seed).unwrap();
            let mut coms_hot = Vec::with_capacity(profile.n_hot());
            for (s1, s2) in hot1.shares().iter().zip(hot2.shares().iter()) {
                let s_be = s1.combine_be(s2).unwrap();
                coms_hot.push(reference_commitment_der60(&s_be).unwrap());
            }
            let c_hot_hash = sha256_coms_hot(&coms_hot);
            let enroll = ss
                .enroll_vault(
                    0,
                    profile,
                    hot1.owner_pubkey(),
                    hot2.owner_pubkey(),
                    &c_hot_hash,
                )
                .unwrap();
            let pub_v = ImmSsVaultPublic::build(
                profile,
                0,
                *hot1.owner_pubkey(),
                *hot2.owner_pubkey(),
                enroll.pk_cold,
                coms_hot,
                enroll.coms_cold.clone(),
            )
            .unwrap();
            assert!(pub_v.audit.script_bytes <= 3_600);
            assert!(pub_v.audit.consensus_ops <= 201);
            assert_eq!(pub_v.audit.dead_zone_hits, 0);
            assert!(pub_v.audit.zero_ripemd);
            // Exact Hub-CMSV + Post-ENDIF OP_CODESEPARATOR Dual-52 alignment!
            assert_eq!(pub_v.audit.d_pre_lens[6], 372);
            assert_eq!(pub_v.audit.d_pre_lens[9], 308);
            eprintln!(
                "[ImmSS-2of3 Hub-CMSV] {}: {} B / {} ops | dz={} | D6={} B / D9={} B (Dual-52)",
                profile.id(),
                pub_v.audit.script_bytes,
                pub_v.audit.consensus_ops,
                pub_v.audit.dead_zone_hits,
                pub_v.audit.d_pre_lens[6],
                pub_v.audit.d_pre_lens[9],
            );
        }
    }

    #[test]
    fn regression_h1_hi16_bit15_flip_rejected_and_zero_shares_leak() {
        let profile = ImmSsProfile::TestBalanced;
        let pfx_seed = [0x41u8; 32];
        let mut hot1 =
            HotParty::generate(profile, 7, HotPartyId::Hot1, &[0x42u8; 32], &pfx_seed).unwrap();
        let mut hot2 =
            HotParty::generate(profile, 7, HotPartyId::Hot2, &[0x43u8; 32], &pfx_seed).unwrap();

        let sid12 = [0x51u8; 32];
        let sid21 = [0x52u8; 32];
        let (msg2_12, st12) = run_2pc_direction(
            hot1.shares(),
            hot2.shares(),
            &sid12,
            GcDirection::Hot1ToHot2,
            &[0x61u8; 32],
            &[0x62u8; 32],
        )
        .unwrap();
        let (msg2_21, _st21) = run_2pc_direction(
            hot2.shares(),
            hot1.shares(),
            &sid21,
            GcDirection::Hot2ToHot1,
            &[0x63u8; 32],
            &[0x64u8; 32],
        )
        .unwrap();

        // H1 ATTACK: Malicious party flips bit 15 (`0x8000`) in `hi16_offsets[0]`!
        let mut forged = msg2_12.clone();
        forged.hi16_offsets[0] ^= 0x8000;

        // 1. Garbler output-label MAC verification MUST reject immediately!
        assert!(matches!(
            verify_2pc_eval_message(&st12, &forged),
            Err(MultisigError::Auth(_))
        ));
        // 2. Dual-Execution commit-then-reveal equality MUST reject immediately!
        assert!(matches!(
            finalize_dual_exec_equality(hot1.shares(), &forged, &msg2_21),
            Err(MultisigError::Auth(_))
        ));
        // 3. Because 2PC failed, Hot2 NEVER installed combined_hi32 and MUST refuse open_for_spend (zero shares leaked)!
        let ss = SeedSigner::new([0x77u8; 32]).unwrap();
        let enroll = ss
            .enroll_vault(
                7,
                profile,
                hot1.owner_pubkey(),
                hot2.owner_pubkey(),
                &sha256_coms_hot(&msg2_12.commitments),
            )
            .unwrap();
        let public = ImmSsVaultPublic::build(
            profile,
            7,
            *hot1.owner_pubkey(),
            *hot2.owner_pubkey(),
            enroll.pk_cold,
            msg2_12.commitments.clone(),
            enroll.coms_cold,
        )
        .unwrap();
        let dummy_tx = Transaction {
            version: Version::TWO,
            lock_time: LockTime::from_consensus(100),
            input: vec![TxIn {
                previous_output: OutPoint {
                    txid: Txid::from_byte_array([0xabu8; 32]),
                    vout: 0,
                },
                script_sig: ScriptBuf::new(),
                sequence: Sequence(0x8000_0001),
                witness: Witness::new(),
            }],
            output: vec![TxOut {
                value: Amount::from_sat(9_990_000),
                script_pubkey: p2wpkh_spk(0x01),
            }],
        };
        assert!(hot2.combined_hi32().is_none());
        assert!(matches!(
            hot2.open_for_spend(&public, &dummy_tx, 0, 10_000_000),
            Err(MultisigError::Auth(_))
        ));
        let _ = &mut hot1;
    }

    #[test]
    fn audit_h3_h4_g1_g2_g3_g4_hardening_regressions() {
        // H3 / G3: Reject all-zero seeds, duplicate session IDs, and reflected directions!
        assert!(matches!(
            SeedSigner::new([0u8; 32]),
            Err(MultisigError::InvalidSeed(_))
        ));
        assert!(matches!(
            HotParty::generate(
                ImmSsProfile::Balanced,
                0,
                HotPartyId::Hot1,
                &[0u8; 32],
                &[1u8; 32]
            ),
            Err(MultisigError::InvalidSeed(_))
        ));
        let mut h1 = HotParty::generate(
            ImmSsProfile::TestBalanced,
            0,
            HotPartyId::Hot1,
            &[0x11u8; 32],
            &[0x12u8; 32],
        )
        .unwrap();
        let mut h2 = HotParty::generate(
            ImmSsProfile::TestBalanced,
            0,
            HotPartyId::Hot2,
            &[0x13u8; 32],
            &[0x12u8; 32],
        )
        .unwrap();
        assert!(matches!(
            mint_imm_ss_hot_pool(
                &mut h1,
                &mut h2,
                &[0x22u8; 32],
                &[0x22u8; 32],
                &[0x31u8; 32],
                &[0x32u8; 32]
            ),
            Err(MultisigError::InvalidSeed(_))
        ));
        assert!(matches!(
            mint_imm_ss_hot_pool(
                &mut h1,
                &mut h2,
                &[0x21u8; 32],
                &[0x22u8; 32],
                &[0x31u8; 32],
                &[0x31u8; 32]
            ),
            Err(MultisigError::InvalidSeed(_))
        ));

        // H4: Safe d <= 56 arithmetic (no l_hi - 2 underflow or panic!).
        assert!(matches!(hi32_safe_bounds(56), Err(MultisigError::Range(_))));
        assert!(matches!(hi32_safe_bounds(55), Err(MultisigError::Range(_))));
        assert!(matches!(hi32_safe_bounds(40), Err(MultisigError::Range(_))));
        assert!(hi32_safe_bounds(57).is_ok());
        assert!(matches!(hi36_safe_bounds(55), Err(MultisigError::Range(_))));
        assert!(hi36_safe_bounds(56).is_ok());
        assert!(hi36_safe_bounds(57).is_ok());

        // G1: Session-ID & direction binding in Base OT!
        let (q, _st) = ot_garbler_init(&[0xaa; 32], GcDirection::Hot1ToHot2, &[0xbb; 32]).unwrap();
        assert!(ot_evaluator_respond(
            &[0xac; 32], // wrong session_id
            GcDirection::Hot1ToHot2,
            &[0xcc; 32],
            &q,
            &[true; 16],
        )
        .is_err());
        assert!(ot_evaluator_respond(
            &[0xaa; 32],
            GcDirection::Hot2ToHot1, // wrong direction (reflection)
            &[0xcc; 32],
            &q,
            &[true; 16],
        )
        .is_err());

        // G2: Bounded wire deserialization caps reject oversized & malformed frames!
        assert!(matches!(
            SpendRequest::from_bytes(&vec![0xa0u8; MAX_SPEND_REQUEST_BYTES + 1]),
            Err(MultisigError::Wire(_))
        ));
        assert!(matches!(
            SpendResponse::from_bytes(&vec![0u8; SPEND_RESPONSE_BYTES + 1]),
            Err(MultisigError::Wire(_))
        ));
        assert!(matches!(
            Gc2PcBatchMsg2::from_bytes(&vec![0u8; crate::gc3pc::MAX_2PC_MSG2_BYTES + 1]),
            Err(MultisigError::Wire(_))
        ));
        assert!(matches!(
            OtBaseQuery::from_bytes(&vec![0u8; crate::gc3pc::MAX_OT_BASE_QUERY_BYTES + 1]),
            Err(MultisigError::Wire(_))
        ));
        assert!(matches!(
            OtEvalResponse::from_bytes(&[0u8; 4]),
            Err(MultisigError::Wire(_))
        ));
        assert!(matches!(
            OtCiphertexts::from_bytes(&[0u8; 4]),
            Err(MultisigError::Wire(_))
        ));
        assert!(matches!(
            SpendOpeningQr::from_bytes(&vec![0x23u8; 600]),
            Err(MultisigError::Wire(_))
        ));

        // G4: Invalid / overlapping prefixes rejected!
        assert!(crate::validate_aligned_cell_prefixes(&[0x0100, 0x0150]).is_err());
        assert!(crate::validate_aligned_cell_prefixes(&[0x0050]).is_err());
    }

    #[test]
    fn live_imm_ss_all_3_quorums_seedsigner_wire_and_core26_verified() {
        let profile = ImmSsProfile::TestBalanced;
        let vault_idx = 42u32;
        let pfx_seed = [0x81u8; 32];

        // 1. Real Hardened Dual-Execution 2PC-GC minting of all N_hot = 55 commitments + H1!
        let mut hot1 = HotParty::generate(
            profile,
            vault_idx,
            HotPartyId::Hot1,
            &[0x82u8; 32],
            &pfx_seed,
        )
        .unwrap();
        let mut hot2 = HotParty::generate(
            profile,
            vault_idx,
            HotPartyId::Hot2,
            &[0x83u8; 32],
            &pfx_seed,
        )
        .unwrap();
        let t_2pc = Instant::now();
        let (coms_hot, combined_hi32) = mint_imm_ss_hot_pool(
            &mut hot1,
            &mut hot2,
            &[0x91u8; 32],
            &[0x92u8; 32],
            &[0x93u8; 32],
            &[0x94u8; 32],
        )
        .unwrap();
        let ms_2pc = t_2pc.elapsed().as_secs_f64() * 1000.0;

        // 2. Stateless SeedSigner enrollment (16 B enrollment_mac, ZERO MPC, ZERO flash!).
        let ss = SeedSigner::new([0x84u8; 32]).unwrap();
        let c_hot_hash = sha256_coms_hot(&coms_hot);
        let enroll = ss
            .enroll_vault(
                vault_idx,
                profile,
                hot1.owner_pubkey(),
                hot2.owner_pubkey(),
                &c_hot_hash,
            )
            .unwrap();
        let public = ImmSsVaultPublic::build(
            profile,
            vault_idx,
            *hot1.owner_pubkey(),
            *hot2.owner_pubkey(),
            enroll.pk_cold,
            coms_hot,
            enroll.coms_cold.clone(),
        )
        .unwrap();
        assert_eq!(public.audit.d_pre_lens[6], 372);
        assert_eq!(public.audit.d_pre_lens[9], 308);
        let spk = public.script_pubkey();
        let amount = 80_000_000u64;

        // --- QUORUM 1: OP_IF Hot1 + Hot2 ---
        let base_hot = Transaction {
            version: Version::TWO,
            lock_time: LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint {
                    txid: Txid::from_byte_array(sha256_bytes(b"immss-hot")),
                    vout: 0,
                },
                script_sig: ScriptBuf::new(),
                sequence: Sequence(0x8000_0001),
                witness: Witness::new(),
            }],
            output: vec![
                TxOut {
                    value: Amount::from_sat(50_000_000),
                    script_pubkey: p2wpkh_spk(0x01),
                },
                TxOut {
                    value: Amount::from_sat(29_994_000),
                    script_pubkey: p2wpkh_spk(0x02),
                },
            ],
        };
        let found_hot = grind_imm_ss_hot(
            &public,
            &combined_hi32,
            &base_hot,
            0,
            amount,
            &[0xa1u8; 32],
            16,
            1 << 23,
        )
        .unwrap();
        let open1 = hot1
            .open_for_spend(&public, &found_hot.tx, 0, amount)
            .unwrap();
        let open2 = hot2
            .open_for_spend(&public, &found_hot.tx, 0, amount)
            .unwrap();

        // H2 regression: Hot1 MUST reject a second spend with a DIFFERENT txid!
        let mut second_tx = found_hot.tx.clone();
        second_tx.output[0].value = Amount::from_sat(49_000_000);
        assert!(hot1.open_for_spend(&public, &second_tx, 0, amount).is_err());

        let tx_hot = assemble_imm_ss_hot_spend(
            &public,
            &found_hot.tx,
            0,
            amount,
            &found_hot.sol,
            &open1,
            &open2,
        )
        .unwrap();
        core26_accept(&tx_hot, &spk, amount, "ImmSS-2of3 OP_IF Hot1+Hot2");

        // --- QUORUM 2 & 3: OP_ELSE Hot1 + Cold AND Hot2 + Cold (ZERO CSV WAIT!) ---
        let mut sample_cold_tx = None;
        for (q_idx, hot_role) in [HotPartyId::Hot1, HotPartyId::Hot2].iter().enumerate() {
            let mut fresh_hot = HotParty::generate(
                profile,
                vault_idx,
                *hot_role,
                if *hot_role == HotPartyId::Hot1 {
                    &[0x82u8; 32]
                } else {
                    &[0x83u8; 32]
                },
                &pfx_seed,
            )
            .unwrap();

            // Full 2-output (payment + change) Cold spend!
            let base_cold = Transaction {
                version: Version::TWO,
                lock_time: LockTime::ZERO,
                input: vec![TxIn {
                    previous_output: OutPoint {
                        txid: Txid::from_byte_array(sha256_bytes(&[0xee, q_idx as u8])),
                        vout: 0,
                    },
                    script_sig: ScriptBuf::new(),
                    sequence: Sequence(0x8000_0001),
                    witness: Witness::new(),
                }],
                output: vec![
                    TxOut {
                        value: Amount::from_sat(60_000_000),
                        script_pubkey: p2wpkh_spk(0x10 + q_idx as u8),
                    },
                    TxOut {
                        value: Amount::from_sat(19_994_000),
                        script_pubkey: p2wpkh_spk(0x20 + q_idx as u8),
                    },
                ],
            };
            let found_cold = grind_imm_ss_cold(
                &public,
                &enroll,
                &base_cold,
                0,
                amount,
                &[0xb0u8 + q_idx as u8; 32],
                16,
                1 << 24,
            )
            .unwrap();

            // Encode SpendRequest -> MUST fit in <= 253 B (1 single static V11-L QR)!
            let req = SpendRequest::from_tx_and_solution(
                &public,
                &enroll,
                &found_cold.tx,
                0,
                amount,
                &found_cold.sol,
            )
            .unwrap();
            let req_bytes = req.to_bytes().unwrap();
            assert!(
                req_bytes.len() <= MAX_SPEND_REQUEST_BYTES,
                "SpendRequest {} B > 253 B",
                req_bytes.len()
            );
            let req_dec = SpendRequest::from_bytes(&req_bytes).unwrap();

            // Tampered enrollment_mac MUST be rejected by SeedSigner!
            let mut bad_req = req_dec.clone();
            bad_req.enrollment_mac[0] ^= 0x01;
            assert!(matches!(
                ss.sign_request(&bad_req),
                Err(MultisigError::Auth(_))
            ));

            // Stateless SeedSigner signs without C_Hot or C_Cold!
            let t_ss = Instant::now();
            let resp = ss.sign_request(&req_dec).unwrap();
            let ss_us = t_ss.elapsed().as_secs_f64() * 1000.0;
            let resp_bytes = resp.to_bytes();
            assert_eq!(resp_bytes.len(), SPEND_RESPONSE_BYTES); // Exact 516 B!
            let resp_dec = SpendResponse::from_bytes(&resp_bytes).unwrap();

            let hot_sig = fresh_hot
                .cosign_cold_spend(&public, &found_cold.tx, 0, amount)
                .unwrap();
            let tx_cold = assemble_imm_ss_cold_spend(
                &public,
                &found_cold.tx,
                0,
                amount,
                &found_cold.sol,
                &hot_sig,
                &resp_dec,
            )
            .unwrap();
            core26_accept(
                &tx_cold,
                &spk,
                amount,
                &format!("ImmSS-2of3 OP_ELSE {hot_role:?}+Cold (ZERO CSV)"),
            );
            eprintln!(
                "[ImmSS-2of3] {hot_role:?}+Cold: 2PC-GC(N=55)={ms_2pc:.1}ms, SpendReq={}B (<=253B), SeedSigner={ss_us:.3}ms, SpendResp={}B, vsize={}vB -> Core 26.0 PASS",
                req_bytes.len(),
                resp_bytes.len(),
                tx_cold.vsize()
            );
            sample_cold_tx = Some(tx_cold);
        }

        // --- ADVERSARIAL REJECTIONS IN REAL BITCOIN CORE 26.0 ---
        let tx_cold = sample_cold_tx.unwrap();
        let wlen = tx_cold.input[0].witness.len();

        // 1. Reject Cold-only (1-of-3: remove Hot sig at bottom witness[1])!
        let mut bad_cold_only = tx_cold.clone();
        let mut wv: Vec<Vec<u8>> = bad_cold_only.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv.remove(1);
        bad_cold_only.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_cold_only, &spk, amount, "ImmSS Cold-only 1-of-3");

        // 2. Reject duplicate sigs {Hot1, Hot1} in Hub-CMSV!
        let mut bad_dup = tx_hot.clone();
        let mut wv: Vec<Vec<u8>> = bad_dup.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        let s0 = wv[1].clone();
        wv[2] = s0;
        bad_dup.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_dup, &spk, amount, "ImmSS duplicate sigs");

        // 3. Reject MINIMALIF [0x02] under Flags::STANDARD, AND forged MINIMALIF=false opening in Core 26.0!
        let mut bad_mif = tx_hot.clone();
        let mut wv: Vec<Vec<u8>> = bad_mif.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv[wlen - 2] = vec![0x02]; // branch selector sits immediately below witnessScript
        bad_mif.input[0].witness = Witness::from_slice(&wv);
        assert!(verify_input(&bad_mif, 0, &spk, amount, Flags::STANDARD).is_err());
        wv[3][10] ^= 0x01; // corrupt Sigma_8 (now at index 3 above [dummy, sig0, sig1])
        bad_mif.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_mif, &spk, amount, "ImmSS MINIMALIF=false forgery");

        // 4. Reject cross-branch replay (Hot openings on OP_ELSE)!
        let mut bad_xbr = tx_hot.clone();
        let mut wv: Vec<Vec<u8>> = bad_xbr.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv[wlen - 2] = vec![];
        bad_xbr.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_xbr, &spk, amount, "ImmSS cross-branch replay");

        // 5. Reject ECDSA bitflip & deferred tag bitflip!
        let mut bad_ecdsa = tx_cold.clone();
        let mut wv: Vec<Vec<u8>> = bad_ecdsa.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv[2][10] ^= 0x01;
        bad_ecdsa.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_ecdsa, &spk, amount, "ImmSS Cold ECDSA bitflip");

        let mut bad_tag = tx_cold.clone();
        let mut wv: Vec<Vec<u8>> = bad_tag.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv[36][0] ^= 0x01; // Tag_4 sits at 3 + 33 = 36
        bad_tag.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_tag, &spk, amount, "ImmSS Cold tag bitflip");
    }
}
