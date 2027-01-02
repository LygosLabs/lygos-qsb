//! Zero-weak-hash Legacy PQSB with four components (`legacy-124-h256`): bare legacy lock
//! (`K = 166`, `n = [17, 18, 19, 19]`, `d = [56, 56, 56, 56]`, `t = [4, 4, 4]`) using pure
//! `OP_SHA256` and `OP_HASH256` — **zero `OP_SHA1`, zero `OP_HASH160`, zero `OP_RIPEMD160`**.
//!
//! Upgrades `legacy-124` from `~76 b` bare-script Grover preimage resistance at rest to
//! **`124.05 b` (`+48 b`)** while keeping `124.0 b` in-flight security, exact `9,997 B <= 10,000 B`
//! bare script size, and `199 / 201` consensus ops:
//! - scalar commitments: `SHA256(Sigma)` (32 B), checked with `OP_SHA256 OP_EQUALVERIFY`;
//! - list commitments: `C_e = HASH256(SHA256(x_e)) = SHA256^3(x_e)` (32 B):
//!   - repetition 1 opens `x_e` (`OP_SHA256 OP_HASH256`),
//!   - repetition 2 opens `SHA256(x_e)` (`OP_HASH256`),
//!   - repetition 3 opens `SHA256(SHA256(x_e))` (`OP_SHA256`).

#![allow(
    clippy::indexing_slicing,
    reason = "repetition indices run over 0..4 on the layout's fixed arrays; choices are range-checked before indexing"
)]

use std::collections::HashMap;

use bitcoin::hashes::{sha256, Hash};
use bitcoin::Transaction;
use zeroize::{Zeroize, Zeroizing};

use crate::derive::{
    legacy_h256_list_commitment, legacy_h256_scalar_commitment, opening, LegacySecrets,
};
use crate::kind::{Layout, LegacyLayout, LockKind};
use crate::legacy::{
    build_script_generic, check_choice_for, check_paying_for, digests_for, discloses_for,
    first_code_for, script_sig_for, second_code_for, spend_size_for, validate_legacy_parts,
    witness_labels_for, Built, Lab, LegacyChoice, LegacyHashOps,
};
use crate::predicate::{self, check_windows};
use crate::script::{tokenize, OP_HASH160, OP_HASH256, OP_RIPEMD160, OP_SHA1, OP_SHA256};
use crate::spend::Funding;
use crate::u256::U256;
use crate::{derive, ec, Network, QsbError};

/// Exact compiled bare script byte length for production `legacy-124-h256` (`<= 10,000 B`).
pub const SCRIPT_BYTES: usize = 9_997;
/// Exact consensus opcode count for production `legacy-124-h256` (`<= 201`).
pub const SCRIPT_OPS: usize = 199;
/// List length `K = 166` for production `legacy-124-h256`.
pub const LIST_LEN: usize = 166;
/// Scalar vector lengths `n = [17, 18, 19, 19]` for production `legacy-124-h256`.
pub const SCALAR_COUNTS: [usize; 4] = [17, 18, 19, 19];

/// What each repetition's opened list entry is hashed with before `OP_EQUALVERIFY` under pure SHA-256.
fn open_ops_h256(i: usize) -> &'static [u8] {
    match i {
        1 => &[OP_SHA256, OP_HASH256],
        2 => &[OP_HASH256],
        _ => &[OP_SHA256],
    }
}

const LEGACY_H256_OPS: LegacyHashOps = LegacyHashOps {
    scalar_op: OP_SHA256,
    open_ops: open_ops_h256,
};

/// Verify that a compiled script contains zero `OP_SHA1` (`0xa7`), `OP_RIPEMD160` (`0xa6`), or
/// `OP_HASH160` (`0xa9`) opcodes on instruction boundaries (walking push lengths via [`tokenize`]
/// so push data bytes are never confused with opcodes).
pub fn assert_zero_ripemd_sha1(script: &[u8]) -> Result<(), QsbError> {
    for tok in tokenize(script)? {
        if tok.data.is_none() && matches!(tok.op, OP_SHA1 | OP_RIPEMD160 | OP_HASH160) {
            return Err(QsbError::Setup(format!(
                "legacy-124-h256 forbidden weak-hash opcode {:#04x}",
                tok.op
            )));
        }
    }
    Ok(())
}

/// Public parts of a `legacy-124-h256` vault: what the bare funding output commits to and what a
/// verifier needs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegacyH256Public {
    /// The layout.
    pub layout: LegacyLayout,
    /// The four vectors' scalar commitments `SHA256(Sigma)` (32 B).
    pub scoms: [Vec<[u8; 32]>; 4],
    /// The list's commitments `C_1 .. C_K = SHA256^3(x_e)` (32 B).
    pub coms: Vec<[u8; 32]>,
    /// The co-signature key.
    pub pubkey: [u8; 33],
    /// The dummy signatures `J_1 .. J_K`.
    pub dummies: Vec<[u8; 9]>,
    /// The bare lock script (funding output `scriptPubKey`).
    pub script: Vec<u8>,
    /// Each repetition's digest starts: `(first, second)`.
    pub seps: [(usize, usize); 4],
    /// Canonical upper bounds for every `Mi` and `Idx` scriptSig number.
    pub limits: HashMap<Lab, i64>,
}

impl LegacyH256Public {
    /// From the public parts of a vault of `kind`, checked against its layout, consensus limits,
    /// and zero-`OP_SHA1`/`OP_RIPEMD160`/`OP_HASH160`.
    pub fn for_kind(
        kind: LockKind,
        scoms: [Vec<[u8; 32]>; 4],
        coms: Vec<[u8; 32]>,
        pubkey: [u8; 33],
    ) -> Result<Self, QsbError> {
        let Layout::LegacyH256(layout) = kind.layout() else {
            return Err(QsbError::Setup(format!("{kind} is not a legacy-h256 kind")));
        };
        Self::from_parts(layout, scoms, coms, pubkey)
    }

    /// From the public parts under any layout. Test builds only: production takes the kind's layout.
    #[cfg(any(test, feature = "test-lengths"))]
    pub fn new(
        layout: LegacyLayout,
        scoms: [Vec<[u8; 32]>; 4],
        coms: Vec<[u8; 32]>,
        pubkey: [u8; 33],
    ) -> Result<Self, QsbError> {
        Self::from_parts(layout, scoms, coms, pubkey)
    }

    fn from_parts(
        layout: LegacyLayout,
        scoms: [Vec<[u8; 32]>; 4],
        coms: Vec<[u8; 32]>,
        pubkey: [u8; 33],
    ) -> Result<Self, QsbError> {
        let (dummies, built) =
            validate_legacy_parts(&layout, &scoms, &coms, &pubkey, LEGACY_H256_OPS)?;
        assert_zero_ripemd_sha1(&built.script)?;
        Ok(Self {
            layout,
            scoms,
            coms,
            pubkey,
            dummies,
            script: built.script,
            seps: built.seps,
            limits: built.limits,
        })
    }

    /// The registry's script hash: SHA-256 of the bare scriptPubKey, lowercase hex.
    pub fn script_hash(&self) -> String {
        hex::encode(sha256::Hash::hash(&self.script).to_byte_array())
    }

    /// The scriptSig items, bottom first: repetitions 3, 2, 1, then repetition 0, then the co-signature.
    pub fn witness_labels(&self) -> Vec<Lab> {
        witness_labels_for(self.layout.t)
    }

    /// Validate `choice` against the layout's vector and list sizes.
    pub fn check_choice(&self, choice: &LegacyChoice) -> Result<(), QsbError> {
        check_choice_for(&self.layout, choice)
    }

    /// Whether `tx`'s scriptSig carries exactly the honest scalar and list numbers of `choice`.
    pub fn discloses(&self, tx: &Transaction, choice: &LegacyChoice) -> bool {
        let Ok(built) = self.build(choice) else {
            return false;
        };
        discloses_for(tx, &self.witness_labels(), &built.honest)
    }

    fn build(&self, choice: &LegacyChoice) -> Result<Built, QsbError> {
        build_script_generic(
            &self.layout,
            &self.scoms,
            &self.coms,
            &self.dummies,
            &self.pubkey,
            choice,
            LEGACY_H256_OPS,
        )
    }

    /// The script code a repetition's first digest signs: from its start, with this choice's dummy
    /// signatures deleted and separators stripped.
    pub fn first_code(&self, i: usize, choice: &LegacyChoice) -> Vec<u8> {
        first_code_for(&self.script, &self.seps, &self.dummies, i, choice)
    }

    /// The script code a repetition's second digest signs.
    pub fn second_code(&self, i: usize) -> Vec<u8> {
        second_code_for(&self.script, &self.seps, i)
    }

    /// `(z1, z0)` of a repetition for this choice.
    pub fn digests(
        &self,
        tx: &Transaction,
        i: usize,
        choice: &LegacyChoice,
    ) -> Result<([u8; 32], [u8; 32]), QsbError> {
        digests_for(&self.script, &self.seps, &self.dummies, tx, i, choice)
    }

    /// Worst-case spend size (bytes = vBytes for legacy) paying `output_scripts` plus the 34-byte
    /// `OP_RETURN` nonce output.
    pub fn spend_size(&self, output_scripts: &[&[u8]]) -> u64 {
        spend_size_for(&self.layout, &self.limits, output_scripts)
    }
}

/// A `legacy-124-h256` lock with its secrets: all secret scalars, list preimages, cosig key, and
/// DER openings are zeroized on drop.
pub struct LegacyH256Lock {
    public: LegacyH256Public,
    secrets: LegacySecrets,
    /// DER openings of the four scalar vectors, wiped on drop.
    sigmas: Zeroizing<[Vec<Vec<u8>>; 4]>,
}

impl std::fmt::Debug for LegacyH256Lock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LegacyH256Lock")
            .field("script_hash", &self.public.script_hash())
            .finish_non_exhaustive()
    }
}

impl LegacyH256Lock {
    /// Derive vault `index` of `kind` (`LockKind::Legacy124H256`) from the wallet's SLIP-21 key.
    pub fn derive(
        slip21: &[u8; 32],
        network: Network,
        kind: LockKind,
        index: u32,
    ) -> Result<Self, QsbError> {
        let Layout::LegacyH256(layout) = kind.layout() else {
            return Err(QsbError::Setup(format!("{kind} is not a legacy-h256 kind")));
        };
        let key = derive::vault_key(slip21, network, kind, index)?;
        let secrets = derive::legacy_h256(&key, &layout)?;
        Self::build(layout, secrets)
    }

    /// Construct from secrets under any layout. Test builds only.
    #[cfg(any(test, feature = "test-lengths"))]
    pub fn new(layout: LegacyLayout, secrets: LegacySecrets) -> Result<Self, QsbError> {
        Self::build(layout, secrets)
    }

    /// Public parts: bare script, 32-byte commitments, and layout.
    pub fn public(&self) -> &LegacyH256Public {
        &self.public
    }

    fn build(layout: LegacyLayout, secrets: LegacySecrets) -> Result<Self, QsbError> {
        if secrets
            .scalars
            .iter()
            .zip(layout.n)
            .any(|(v, n)| v.len() != n)
            || secrets.list.len() != layout.k
        {
            return Err(QsbError::Setup("secrets do not fit the layout".into()));
        }
        let d_max = layout.d.iter().copied().max().unwrap_or(59);
        for v in &secrets.scalars {
            check_windows(v, d_max)?;
        }
        let scoms = secrets
            .scalars
            .each_ref()
            .map(|v| v.iter().map(legacy_h256_scalar_commitment).collect());
        let coms = secrets
            .list
            .iter()
            .map(legacy_h256_list_commitment)
            .collect();
        let pubkey = ec::mul_g(&secrets.key)?;
        let public = LegacyH256Public::from_parts(layout, scoms, coms, pubkey)?;
        let sigmas = Zeroizing::new(
            secrets
                .scalars
                .each_ref()
                .map(|v| v.iter().map(opening).collect()),
        );
        Ok(Self {
            public,
            secrets,
            sigmas,
        })
    }

    /// Repetition `i`'s sorted signed scalars with their ids (wiped when dropped).
    pub fn table(&self, i: usize) -> Zeroizing<Vec<(U256, u32)>> {
        Zeroizing::new(predicate::signed_table(&self.secrets.scalars[i]))
    }

    /// Whether scalar `j` of repetition `i` passes with sign `e` at `(z0, z1)` with keys off infinity.
    pub fn items_at(
        &self,
        i: usize,
        j: usize,
        e: i8,
        z0: &[u8; 32],
        z1: &[u8; 32],
    ) -> Result<bool, QsbError> {
        let Some(s) = self.secrets.scalars[i].get(j) else {
            return Ok(false);
        };
        if !predicate::is_sign(e) {
            return Ok(false);
        }
        Ok(predicate::sign_of(z0, z1, s, self.public.layout.d[i])? == e
            && predicate::items(z0, z1, s, e)?.is_some())
    }

    /// Whether repetition `i` passes at this choice, and with which sign.
    pub fn sign_at(
        &self,
        tx: &Transaction,
        i: usize,
        choice: &LegacyChoice,
    ) -> Result<i8, QsbError> {
        let (z1, z0) = self.public.digests(tx, i, choice)?;
        let s = self.secrets.scalars[i]
            .get(choice.pick[i])
            .ok_or_else(|| QsbError::Solution("a scalar index past its vector".into()))?;
        predicate::sign_of(&z0, &z1, s, self.public.layout.d[i])
    }

    /// Check an unsigned hit against `funding` without building or releasing any openings.
    pub fn check(
        &self,
        tx: &Transaction,
        funding: &Funding,
        choice: &LegacyChoice,
    ) -> Result<(), QsbError> {
        self.check_paying(tx, funding, choice, None)
    }

    /// [`Self::check`] for a spend whose payment `vault` pays a new bare legacy vault script.
    pub fn check_paying(
        &self,
        tx: &Transaction,
        funding: &Funding,
        choice: &LegacyChoice,
        vault: Option<usize>,
    ) -> Result<(), QsbError> {
        let p = &self.public;
        check_paying_for(
            &p.layout,
            &p.script,
            &p.seps,
            &p.dummies,
            &self.secrets,
            tx,
            funding,
            choice,
            vault,
        )
    }

    pub(crate) fn script_sig(
        &self,
        tx: &Transaction,
        choice: &LegacyChoice,
    ) -> Result<Zeroizing<Vec<u8>>, QsbError> {
        let p = &self.public;
        let built = p.build(choice)?;
        script_sig_for(
            &p.layout,
            &p.script,
            &p.seps,
            &p.dummies,
            &self.secrets,
            &self.sigmas,
            &built,
            tx,
            choice,
        )
    }

    /// Assemble the signed spend of `funding`, returning it only after [`crate::gate::verify_legacy_h256`]
    /// passes it. Refused spends wipe their scriptSig bytes before returning the error.
    pub fn assemble(
        &self,
        tx: &Transaction,
        funding: &Funding,
        choice: &LegacyChoice,
    ) -> Result<Transaction, QsbError> {
        self.assemble_paying(tx, funding, choice, None)
    }

    /// [`Self::assemble`] for a spend whose payment `vault` pays a new bare legacy vault script.
    pub fn assemble_paying(
        &self,
        tx: &Transaction,
        funding: &Funding,
        choice: &LegacyChoice,
        vault: Option<usize>,
    ) -> Result<Transaction, QsbError> {
        let ss = self.script_sig(tx, choice)?;
        let mut out = tx.clone();
        if let Some(input) = out.input.first_mut() {
            input.script_sig = bitcoin::ScriptBuf::from_bytes(ss.to_vec());
        }
        if let Err(e) = crate::gate::verify_legacy_h256_paying(&self.public, funding, &out, vault) {
            for input in &mut out.input {
                std::mem::take(&mut input.script_sig).into_bytes().zeroize();
            }
            return Err(e);
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        assert_zero_ripemd_sha1, LegacyH256Lock, LIST_LEN, SCALAR_COUNTS, SCRIPT_BYTES, SCRIPT_OPS,
    };
    use crate::derive::{self, VaultKey};
    use crate::kind::{test_lengths, Family, Layout, LockKind, VaultLock};
    use crate::script::{count_ops, num, push, OP_HASH160, OP_RIPEMD160, OP_SHA1};
    use crate::spend::{Funding, SearchSeed, SpendTemplate};
    use crate::{gate, reference, Network};
    use bitcoin::absolute::LockTime;
    use bitcoin::transaction::Version;
    use bitcoin::{Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Witness};

    fn dummy_funding(spk: Vec<u8>, amount: u64) -> Funding {
        let tx = Transaction {
            version: Version::ONE,
            lock_time: LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint::null(),
                script_sig: ScriptBuf::from_bytes(vec![0x5b, 1, 2, 3]),
                sequence: Sequence::MAX,
                witness: Witness::new(),
            }],
            output: vec![TxOut {
                value: Amount::from_sat(amount),
                script_pubkey: ScriptBuf::from_bytes(spk),
            }],
        };
        Funding::from_tx(&tx, 0).unwrap()
    }

    #[test]
    fn legacy_124_h256_production_sizes_ops_and_zero_weak_hashes() {
        let Layout::LegacyH256(layout) = LockKind::Legacy124H256.layout() else {
            panic!("expected LegacyH256 layout")
        };
        assert_eq!(layout.k, LIST_LEN);
        assert_eq!(layout.n, SCALAR_COUNTS);
        assert_eq!(layout.d, [56, 56, 56, 56]);
        assert_eq!(layout.t, [4, 4, 4]);

        let s21 = [0x42; 32];
        let VaultLock::LegacyH256(lock) =
            VaultLock::derive(&s21, Network::Mainnet, LockKind::Legacy124H256, 0).unwrap()
        else {
            panic!("expected VaultLock::LegacyH256")
        };
        let p = lock.public();
        assert_eq!(p.script.len(), SCRIPT_BYTES);
        assert_eq!(count_ops(&p.script).unwrap(), SCRIPT_OPS);
        assert_eq!(p.witness_labels().len(), 57);
        assert_zero_ripemd_sha1(&p.script).unwrap();

        let p2wpkh = [0x00u8, 0x14]
            .into_iter()
            .chain([0x22; 20])
            .collect::<Vec<_>>();
        let bound = p.spend_size(&[&p2wpkh]);
        assert_eq!(bound, 1_794);
        assert_eq!(
            LockKind::Legacy124H256
                .spend_vsize_bound(&[&p2wpkh])
                .unwrap(),
            bound
        );
        assert_eq!(
            derive::vault_label(Network::Mainnet, LockKind::Legacy124H256, 0).unwrap(),
            "pqsb/mainnet/legacy-h256/124/v1/vault/0"
        );
    }

    #[test]
    fn assert_zero_ripemd_sha1_rejects_weak_hash_opcodes_and_ignores_push_data() {
        let data_push = push(&[OP_RIPEMD160, OP_SHA1, OP_HASH160, 0x42]);
        assert_zero_ripemd_sha1(&data_push).unwrap();
        for bad_op in [OP_SHA1, OP_RIPEMD160, OP_HASH160] {
            assert!(
                assert_zero_ripemd_sha1(&[bad_op]).is_err(),
                "must reject opcode {bad_op:#04x}"
            );
        }
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn legacy_124_h256_test_length_spend_search_core26_and_negative_tampers() {
        use crate::search::{self, Control, Options, Outcome};

        let layout = test_lengths::legacy_h256();
        let secrets = derive::fixtures::legacy_h256(&VaultKey([0x5b; 32]), &layout).unwrap();
        let lock = LegacyH256Lock::new(layout, secrets).unwrap();
        let p = lock.public();
        assert_eq!(p.script.len(), SCRIPT_BYTES);
        assert_eq!(count_ops(&p.script).unwrap(), SCRIPT_OPS);
        assert_zero_ripemd_sha1(&p.script).unwrap();

        let funding = dummy_funding(p.script.clone(), 100_000);
        let dest = TxOut {
            value: Amount::from_sat(90_000),
            script_pubkey: ScriptBuf::from_bytes(
                [0x00u8, 0x14].into_iter().chain([0x33; 20]).collect(),
            ),
        };
        let tpl = SpendTemplate::for_funding(Family::Legacy, &funding, vec![dest]).unwrap();
        let seed = SearchSeed::saved([0x77; 32]);

        let opts = Options {
            threads: 2,
            nonce_batch: 64,
            subset_batch: 1_024,
            max_nonces: 10_000,
        };
        let control = Control::new();
        let Outcome::Found(found) =
            search::legacy_h256(&lock, &tpl, &seed, None, &control, &opts).unwrap()
        else {
            panic!("test-length legacy-124-h256 search must find a spend");
        };
        let ref_found = reference::legacy_h256(&lock, &tpl, &seed, 0, 10_000)
            .unwrap()
            .expect("reference search must find the same spend");
        assert_eq!(found.k, ref_found.k);
        assert_eq!(found.choice, ref_found.choice);
        assert_eq!(found.tx, ref_found.tx);

        lock.check(&found.tx, &funding, &found.choice).unwrap();
        let signed = lock.assemble(&found.tx, &funding, &found.choice).unwrap();
        assert!(p.discloses(&signed, &found.choice));
        let nonce = gate::verify_legacy_h256(p, &funding, &signed).unwrap();
        assert_eq!(nonce, seed.nonce(found.k));

        let dest_spk = tpl.outputs[0].script_pubkey.as_bytes();
        assert!(
            (signed.vsize() as u64) <= p.spend_size(&[dest_spk]),
            "vsize {} > bound {}",
            signed.vsize(),
            p.spend_size(&[dest_spk])
        );

        let raw = bitcoin::consensus::encode::serialize(&signed);
        bitcoinconsensus::verify_with_flags(
            &p.script,
            funding.amount(),
            &raw,
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .expect("Bitcoin Core 26.0 MUST accept valid legacy-124-h256 spend");

        let mut bad_amt = signed.clone();
        bad_amt.output[0].value = Amount::from_sat(89_999);
        assert!(gate::verify_legacy_h256(p, &funding, &bad_amt).is_err());
        let bad_raw = bitcoin::consensus::encode::serialize(&bad_amt);
        assert!(bitcoinconsensus::verify_with_flags(
            &p.script,
            funding.amount(),
            &bad_raw,
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .is_err());

        let labels = p.witness_labels();
        let tokens = crate::script::tokenize(signed.input[0].script_sig.as_bytes()).unwrap();
        let mut tamper_items: Vec<Vec<u8>> = tokens
            .iter()
            .map(|t| signed.input[0].script_sig.as_bytes()[t.pos..t.pos + t.len].to_vec())
            .collect();
        for target_lab in [
            crate::legacy::Lab::Open(1, 0),
            crate::legacy::Lab::Open(2, 0),
            crate::legacy::Lab::Open(3, 0),
            crate::legacy::Lab::S(0),
            crate::legacy::Lab::T(0),
            crate::legacy::Lab::Cosig,
        ] {
            let idx = labels.iter().position(|l| *l == target_lab).unwrap();
            let mut bad_items = tamper_items.clone();
            let last_byte = bad_items[idx].len() - 1;
            bad_items[idx][last_byte] ^= 0x01;
            let mut bad_tx = signed.clone();
            bad_tx.input[0].script_sig =
                ScriptBuf::from_bytes(bad_items.into_iter().flatten().collect());
            assert!(
                gate::verify_legacy_h256(p, &funding, &bad_tx).is_err(),
                "gate must reject tampered {target_lab:?}"
            );
            let bad_raw = bitcoin::consensus::encode::serialize(&bad_tx);
            assert!(
                bitcoinconsensus::verify_with_flags(
                    &p.script,
                    funding.amount(),
                    &bad_raw,
                    None,
                    0,
                    bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
                )
                .is_err(),
                "Core 26.0 must reject tampered {target_lab:?}"
            );
        }

        let mi0_idx = labels
            .iter()
            .position(|l| *l == crate::legacy::Lab::Mi(0))
            .unwrap();
        tamper_items[mi0_idx] = num(17);
        let mut non_canon = signed.clone();
        non_canon.input[0].script_sig =
            ScriptBuf::from_bytes(tamper_items.into_iter().flatten().collect());
        assert!(gate::verify_legacy_h256(p, &funding, &non_canon).is_err());

        let ckp_ctrl = Control::new();
        ckp_ctrl.cancel();
        let Outcome::Cancelled(ckp) =
            search::legacy_h256(&lock, &tpl, &seed, None, &ckp_ctrl, &opts).unwrap()
        else {
            panic!("cancelled search must return checkpoint")
        };
        let ckp2 = search::Checkpoint::from_bytes(&ckp.to_bytes()).unwrap();
        let Outcome::Found(resumed) =
            search::legacy_h256(&lock, &tpl, &seed, Some(&ckp2), &Control::new(), &opts).unwrap()
        else {
            panic!("resumed search must find spend")
        };
        assert_eq!(resumed.k, found.k);
        assert_eq!(resumed.choice, found.choice);
    }
}
