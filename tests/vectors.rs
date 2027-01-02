//! Byte-exact agreement with the vectors of `tests/vectors/pqsb-v1/gen/gen_vectors.py`: derivation spec v1 from an
//! independent Python implementation, and the locks, scriptSigs and witnesses from Espresso's own code (944bc93).
//! A change here is a change to every vault already funded: regenerate only with a new derivation version.

use std::str::FromStr;

use bitcoin::consensus::{deserialize, serialize};
use bitcoin::{Address, Amount, OutPoint, Script, ScriptBuf, Transaction, TxOut, Txid};
use lygos_qsb::derive::{self, VaultKey};
use lygos_qsb::kind::{test_lengths, Family, Layout, LockKind, VaultLock};
use lygos_qsb::legacy::{LegacyChoice, LegacyLock};
use lygos_qsb::pins::PinsLock;
use lygos_qsb::spend::{Funding, SearchSeed, SpendTemplate};
use lygos_qsb::{gate, reference, Network, QsbError};
use serde_json::Value;

fn vectors() -> Value {
    serde_json::from_str(include_str!("vectors/pqsb-v1/vectors.json")).unwrap()
}

fn layout(id: &str) -> Layout {
    match id {
        "legacy-test" => Layout::Legacy(test_lengths::legacy()),
        "pins-test" => Layout::Pins(test_lengths::pins()),
        _ => LockKind::from_id(id).unwrap().layout(),
    }
}

fn hex32(v: &Value) -> [u8; 32] {
    hex::decode(v.as_str().unwrap())
        .unwrap()
        .try_into()
        .unwrap()
}

fn derive_case(c: &Value) -> (VaultKey, VaultLock) {
    let seed = hex::decode(c["seed"].as_str().unwrap()).unwrap();
    let network = Network::from_label(c["network"].as_str().unwrap()).unwrap();
    let id = c["layout"].as_str().unwrap();
    let layout = layout(id);
    let index = u32::try_from(c["index"].as_u64().unwrap()).unwrap();
    let s21 = derive::slip21_key(&seed);
    assert_eq!(hex::encode(*s21), c["slip21_key"].as_str().unwrap());
    assert_eq!(
        derive::fixtures::vault_label(network, &layout, index).unwrap(),
        c["label"].as_str().unwrap()
    );
    let vk = derive::fixtures::vault_key(&s21, network, &layout, index).unwrap();
    assert_eq!(hex::encode(vk.0), c["vault_key"].as_str().unwrap());
    let hexes = |v: &[lygos_qsb::u256::U256]| {
        v.iter()
            .map(|s| hex::encode(s.to_be_bytes()))
            .collect::<Vec<_>>()
    };
    let want_scalars: Vec<Vec<String>> = serde_json::from_value(c["scalars"].clone()).unwrap();
    let want_list: Vec<String> = serde_json::from_value(c["list"].clone()).unwrap();
    let lock = match layout {
        Layout::Legacy(l) => {
            let s = derive::fixtures::legacy(&vk, &l).unwrap();
            let got: Vec<Vec<String>> = s.scalars.iter().map(|v| hexes(v)).collect();
            assert_eq!(got, want_scalars);
            assert_eq!(
                s.list.iter().map(hex::encode).collect::<Vec<_>>(),
                want_list
            );
            assert_eq!(hex::encode(s.key.to_be_bytes()), c["key"].as_str().unwrap());
            VaultLock::Legacy(Box::new(LegacyLock::new(l, s).unwrap()))
        }
        Layout::Pins(l) => {
            let s = derive::fixtures::pins(&vk, &l).unwrap();
            assert_eq!(vec![hexes(&s.scalars)], want_scalars);
            assert!(want_list.is_empty());
            assert_eq!(hex::encode(s.key.to_be_bytes()), c["key"].as_str().unwrap());
            VaultLock::Pins(Box::new(PinsLock::new(l, s).unwrap()))
        }
        Layout::LegacyH256(_) => panic!("v1 vectors do not include legacy-124-h256"),
        Layout::TagsH256(_) => panic!("v1 vectors do not include tags-h256"),
    };
    // A real kind's vector through the production path: (SLIP-21 key, network, kind, index) and nothing else.
    if let Ok(kind) = LockKind::from_id(id) {
        assert_eq!(
            derive::vault_label(network, kind, index).unwrap(),
            c["label"].as_str().unwrap()
        );
        assert_eq!(
            derive::vault_key(&s21, network, kind, index).unwrap().0,
            vk.0
        );
        let restored = VaultLock::derive(&s21, network, kind, index).unwrap();
        assert_eq!(restored.script_hash(), lock.script_hash());
        assert_eq!(restored.script_pubkey(), lock.script_pubkey());
    }
    (vk, lock)
}

#[test]
fn derivation_and_locks_match_the_independent_vectors() {
    let v = vectors();
    assert_eq!(v["espresso_revision"], "944bc93");
    assert_eq!(v["derivation_version"], 1);
    let cases = v["derivation"].as_array().unwrap();
    assert_eq!(cases.len(), 8);
    for c in cases {
        let (_, lock) = derive_case(c);
        let (script, spk, hash) = match &lock {
            VaultLock::Legacy(l) => (
                l.public().script.clone(),
                l.public().script.clone(),
                l.public().script_hash(),
            ),
            VaultLock::LegacyH256(l) => (
                l.public().script.clone(),
                l.public().script.clone(),
                l.public().script_hash(),
            ),
            VaultLock::Pins(p) => (
                p.public().script.clone(),
                p.public().script_pubkey(),
                p.public().script_hash(),
            ),
            VaultLock::TagsH256(v) => (
                v.public().script.clone(),
                v.public().script_pubkey(),
                v.public().script_hash(),
            ),
        };
        assert_eq!(
            hex::encode(&script),
            c["script"].as_str().unwrap(),
            "{}",
            c["label"]
        );
        assert_eq!(hex::encode(&spk), c["script_pubkey"].as_str().unwrap());
        assert_eq!(hash, c["script_hash"].as_str().unwrap());
    }
}

#[test]
fn spends_match_espresso_byte_for_byte() {
    let v = vectors();
    let cases = v["derivation"].as_array().unwrap();
    let spends = v["spends"].as_array().unwrap();
    assert_eq!(spends.len(), 4);
    for s in spends {
        let c = &cases[usize::try_from(s["case"].as_u64().unwrap()).unwrap()];
        let (_, lock) = derive_case(c);
        let funding = OutPoint {
            txid: Txid::from_str(s["funding_txid"].as_str().unwrap()).unwrap(),
            vout: u32::try_from(s["funding_vout"].as_u64().unwrap()).unwrap(),
        };
        let amount = s["amount"].as_u64().unwrap();
        let outputs: Vec<TxOut> = s["outputs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|o| TxOut {
                value: Amount::from_sat(o[0].as_u64().unwrap()),
                script_pubkey: ScriptBuf::from_bytes(hex::decode(o[1].as_str().unwrap()).unwrap()),
            })
            .collect();
        let seed = hex32(&s["job_seed"]);
        let want_k = s["k"].as_u64().unwrap();
        let want_tx: Transaction =
            deserialize(&hex::decode(s["tx"].as_str().unwrap()).unwrap()).unwrap();
        let funding_of = |spk: Vec<u8>| {
            Funding::unverified(
                funding,
                TxOut {
                    value: Amount::from_sat(amount),
                    script_pubkey: ScriptBuf::from_bytes(spk),
                },
            )
        };
        let signed = match &lock {
            VaultLock::Legacy(l) => {
                let tpl = SpendTemplate::new(Family::Legacy, funding, amount, outputs).unwrap();
                let found = reference::legacy(l, &tpl, &SearchSeed::saved(seed), 0, 10_000)
                    .unwrap()
                    .unwrap();
                assert_eq!(found.k, want_k);
                let want = LegacyChoice {
                    pick: serde_json::from_value(s["pick"].clone()).unwrap(),
                    subs: serde_json::from_value(s["subs"].clone()).unwrap(),
                };
                assert_eq!(found.choice, want);
                let fu = funding_of(l.public().script.clone());
                let signed = l.assemble(&found.tx, &fu, &found.choice).unwrap();
                gate::verify_legacy(l.public(), &fu, &signed).unwrap();
                // The fee bound holds for every frozen spend (the first is 1,806 bytes).
                let scripts: Vec<&[u8]> = tpl
                    .outputs
                    .iter()
                    .map(|o| o.script_pubkey.as_bytes())
                    .collect();
                assert!(signed.vsize() as u64 <= l.public().spend_size(&scripts));
                signed
            }
            VaultLock::Pins(p) => {
                let tpl = SpendTemplate::new(Family::Pins, funding, amount, outputs).unwrap();
                let found = reference::pins(p, &tpl, &SearchSeed::saved(seed), 0, 1_000_000)
                    .unwrap()
                    .unwrap();
                assert_eq!(found.k, want_k);
                let want: Vec<(usize, i8)> = serde_json::from_value(s["sol"].clone()).unwrap();
                assert_eq!(found.sol, want);
                let fu = funding_of(p.public().script_pubkey());
                let signed = p.assemble(&found.tx, &fu, &found.sol).unwrap();
                gate::verify_pins(p.public(), &fu, &signed).unwrap();
                let scripts: Vec<&[u8]> = tpl
                    .outputs
                    .iter()
                    .map(|o| o.script_pubkey.as_bytes())
                    .collect();
                assert!(signed.vsize() as u64 <= p.public().spend_vsize(&scripts));
                signed
            }
            VaultLock::LegacyH256(_) => panic!("v1 vectors do not include legacy-124-h256"),
            VaultLock::TagsH256(_) => panic!("v1 vectors do not include tags-h256"),
        };
        assert_eq!(hex::encode(serialize(&signed)), s["tx"].as_str().unwrap());
        assert_eq!(
            signed.compute_txid().to_string(),
            s["txid"].as_str().unwrap()
        );
        assert_eq!(signed, want_tx);
    }
}

#[test]
fn the_specs_parts_match_the_independent_edge_cases() {
    let v = vectors();
    let e = &v["edges"];
    let key = VaultKey(hex32(&e["key"]));
    let u = |x: &Value| lygos_qsb::u256::U256::from_be_bytes(&hex32(x));
    // The signature-encoding predicate, every condition, including the length byte 18 that plain DER would want.
    for c in e["predicate"].as_array().unwrap() {
        let bytes = hex::decode(c["c"].as_str().unwrap()).unwrap();
        assert_eq!(
            lygos_qsb::script::is_strict_der(&bytes),
            c["reads_as_signature"].as_bool().unwrap(),
            "{}",
            c["why"]
        );
    }
    // Openings: DER with the fixed r and the type byte, padding where the first byte is 0x80 or more.
    for o in e["openings"].as_array().unwrap() {
        assert_eq!(
            hex::encode(derive::opening(&u(&o["s"]))),
            o["sigma"].as_str().unwrap()
        );
    }
    // below(m): the value and the blocks used, rejections included.
    for b in e["below"].as_array().unwrap() {
        let (got, used) =
            derive::fixtures::below(&key, b["purpose"].as_str().unwrap(), &u(&b["m"])).unwrap();
        assert_eq!(got, u(&b["value"]), "{}", b["purpose"]);
        assert_eq!(
            u64::from(used),
            b["blocks"].as_u64().unwrap(),
            "{}",
            b["purpose"]
        );
    }
    for sh in e["shuffle"].as_array().unwrap() {
        let count = usize::try_from(sh["count"].as_u64().unwrap()).unwrap();
        let want: Vec<usize> = serde_json::from_value(sh["cells"].clone()).unwrap();
        assert_eq!(
            derive::fixtures::shuffle(&key, sh["purpose"].as_str().unwrap(), count).unwrap(),
            want
        );
    }
    // The stream's last block, and nothing after it.
    let end = &e["stream_end"];
    let j = u32::try_from(end["j"].as_u64().unwrap()).unwrap();
    let (block, more) =
        derive::fixtures::block_at(&key, end["purpose"].as_str().unwrap(), j).unwrap();
    assert_eq!(hex::encode(block), end["block"].as_str().unwrap());
    assert!(!more, "a block after 2^32 - 1");
    // A commitment already seen is refused and drawn again.
    let seen_case = &e["seen"];
    let mut seen = std::collections::HashSet::new();
    let prefix = seen_case["prefix"].as_str().unwrap();
    let d_max = u8::try_from(seen_case["d_max"].as_u64().unwrap()).unwrap();
    let count = usize::try_from(seen_case["count"].as_u64().unwrap()).unwrap();
    for part in ["first", "second"] {
        let got = derive::fixtures::pins_vector(&key, prefix, d_max, count, &mut seen).unwrap();
        let want: Vec<lygos_qsb::u256::U256> =
            seen_case[part].as_array().unwrap().iter().map(u).collect();
        assert_eq!(got, want, "{part}");
    }
}

/// mpins-80-dev has no independent vector: Espresso publishes no multi-pins code, so its production lock is pinned to
/// what this implementation derived when the kind was added (b3f589853). A change to its script or derivation that
/// keeps every length (which the size tests would miss) breaks here before a restored wallet misses a funded address.
/// The seed is the pins-80 testnet4 case's; the network and index are the kind's own.
#[test]
fn the_multi_pins_production_lock_is_pinned() {
    let v = vectors();
    let c = &v["derivation"][1];
    assert_eq!(c["layout"], "pins-80");
    let seed = hex::decode(c["seed"].as_str().unwrap()).unwrap();
    let s21 = derive::slip21_key(&seed);
    let (network, kind, index) = (Network::Mainnet, LockKind::Mpins80Dev, 1);
    assert_eq!(
        derive::vault_label(network, kind, index).unwrap(),
        "pqsb/mainnet/mpins-dev/80/v1/vault/1"
    );
    assert_eq!(
        hex::encode(derive::vault_key(&s21, network, kind, index).unwrap().0),
        "8cbeb2addbf57f8460143af4a6a8786bd739966af35a6cb76d9f924b34c10607"
    );
    let lock = VaultLock::derive(&s21, network, kind, index).unwrap();
    assert_eq!(
        hex::encode(lock.script_pubkey()),
        "002035ebd0eb5fce1d7c0750b5af0942053dfdaebc22cc2acea7ad2531e91c837c85"
    );
    assert_eq!(
        lock.script_hash(),
        "1499babb484359bf476ee28b85a9ffcf15ab4ccb1b25cd8487ce43b404ed5ee4"
    );
}

#[test]
fn receive_derivation_and_locks_match_the_independent_vectors() {
    let v: Value = serde_json::from_str(include_str!("vectors/receive-v1/vectors.json")).unwrap();
    assert_eq!(v["spec"], "receive vault v1");
    assert_eq!(v["derivationVersion"], 1);
    let cases = v["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 8);
    let Layout::Pins(tags_layout) = LockKind::Tags80.layout() else {
        panic!("tags-80 is a pins layout");
    };
    for c in cases {
        let seed = hex::decode(c["seed"].as_str().unwrap()).unwrap();
        let network = Network::from_label(c["network"].as_str().unwrap()).unwrap();
        let kind = LockKind::from_id(c["kind"].as_str().unwrap()).unwrap();
        assert_eq!(kind, LockKind::Tags80);
        assert!(kind.supports_receive());
        let index = u32::try_from(c["index"].as_u64().unwrap()).unwrap();

        let s21 = derive::slip21_key(&seed);
        assert_eq!(hex::encode(*s21), c["slip21Key"].as_str().unwrap());
        let label = derive::receive_label(network, kind, index).unwrap();
        assert_eq!(label, c["label"].as_str().unwrap());
        let vk = derive::receive_key(&s21, network, kind, index).unwrap();
        assert_eq!(hex::encode(vk.0), c["vaultKey"].as_str().unwrap());

        let secrets = derive::fixtures::pins(&vk, &tags_layout).unwrap();
        let got_scalars: Vec<String> = secrets
            .scalars
            .iter()
            .map(|s| hex::encode(s.to_be_bytes()))
            .collect();
        let want_scalars: Vec<String> = serde_json::from_value(c["scalars"].clone()).unwrap();
        assert_eq!(got_scalars, want_scalars, "{label}");
        assert_eq!(
            hex::encode(secrets.key.to_be_bytes()),
            c["key"].as_str().unwrap(),
            "{label}"
        );

        let pins_lock = PinsLock::derive_receive(&s21, network, kind, index).unwrap();
        let pub_parts = pins_lock.public();
        assert_eq!(
            hex::encode(pub_parts.pubkey),
            c["pubkey"].as_str().unwrap(),
            "{label}"
        );
        assert_eq!(
            hex::encode(&pub_parts.script),
            c["script"].as_str().unwrap(),
            "{label}"
        );
        let spk = pub_parts.script_pubkey();
        assert_eq!(
            hex::encode(&spk),
            c["scriptPubKey"].as_str().unwrap(),
            "{label}"
        );
        assert_eq!(
            pub_parts.script_hash(),
            c["scriptHash"].as_str().unwrap(),
            "{label}"
        );
        assert_eq!(
            hex::encode(pins_lock.proven_script_pubkey().unwrap()),
            c["scriptPubKey"].as_str().unwrap(),
            "{label}"
        );
        let address = Address::from_script(Script::from_bytes(&spk), network.address_network())
            .unwrap()
            .to_string();
        assert_eq!(address, c["address"].as_str().unwrap(), "{label}");

        let vault_lock = VaultLock::derive_receive(&s21, network, kind, index).unwrap();
        assert_eq!(vault_lock.script_pubkey(), spk, "{label}");
        assert_eq!(vault_lock.funding_script_pubkey().unwrap(), spk, "{label}");
        assert_eq!(vault_lock.script_hash(), pub_parts.script_hash(), "{label}");

        // The receive and vault branches stay distinct at the same (seed, network, tags-80, index).
        let standard_key = derive::vault_key(&s21, network, kind, index).unwrap();
        assert_ne!(vk.0, standard_key.0, "{label}");
        let reg = derive::registry_root(&seed);
        assert_ne!(
            *derive::receive_credential_key(&reg, network, kind, index).unwrap(),
            *derive::credential_key(&reg, network, kind, index).unwrap(),
            "{label}"
        );
        let standard_lock = PinsLock::derive(&s21, network, kind, index).unwrap();
        assert_ne!(pub_parts.script, standard_lock.public().script, "{label}");
        assert_ne!(spk, standard_lock.public().script_pubkey(), "{label}");
        assert_ne!(
            pub_parts.script_hash(),
            standard_lock.public().script_hash(),
            "{label}"
        );
    }
}

#[test]
fn receive_derivation_refuses_unsupported_kinds_and_out_of_range_indices() {
    let s21 = [0x42; 32];
    let reg = [0x24; 32];
    let assert_unsupported = |err: QsbError, kind: LockKind| {
        assert!(
            matches!(err, QsbError::Setup(ref m) if m.contains("does not support receive vaults")),
            "{kind}: unexpected error {err:?}"
        );
    };
    for kind in LockKind::ALL {
        assert_eq!(kind.supports_receive(), kind == LockKind::Tags80, "{kind}");
        if kind.supports_receive() {
            continue;
        }
        assert_unsupported(
            derive::receive_label(Network::Mainnet, kind, 0).unwrap_err(),
            kind,
        );
        assert_unsupported(
            derive::receive_key(&s21, Network::Mainnet, kind, 0).unwrap_err(),
            kind,
        );
        assert_unsupported(
            derive::receive_credential_key(&reg, Network::Mainnet, kind, 0).unwrap_err(),
            kind,
        );
        assert_unsupported(
            PinsLock::derive_receive(&s21, Network::Mainnet, kind, 0).unwrap_err(),
            kind,
        );
        assert_unsupported(
            VaultLock::derive_receive(&s21, Network::Mainnet, kind, 0).unwrap_err(),
            kind,
        );
    }
    for bad in [1 << 31, u32::MAX] {
        assert_eq!(
            derive::receive_label(Network::Mainnet, LockKind::Tags80, bad).unwrap_err(),
            QsbError::IndexRange(bad)
        );
        assert_eq!(
            derive::receive_key(&s21, Network::Mainnet, LockKind::Tags80, bad).unwrap_err(),
            QsbError::IndexRange(bad)
        );
        assert_eq!(
            derive::receive_credential_key(&reg, Network::Mainnet, LockKind::Tags80, bad)
                .unwrap_err(),
            QsbError::IndexRange(bad)
        );
        assert_eq!(
            PinsLock::derive_receive(&s21, Network::Mainnet, LockKind::Tags80, bad).unwrap_err(),
            QsbError::IndexRange(bad)
        );
        assert_eq!(
            VaultLock::derive_receive(&s21, Network::Mainnet, LockKind::Tags80, bad).unwrap_err(),
            QsbError::IndexRange(bad)
        );
    }
}

/// Deterministic derivation, script-body embedding, zero-RIPEMD verification, and real
/// `bitcoinconsensus` spend vectors for `tags-79-h256-turbo` (live production difficulty!),
/// `tags-85-h256` (`W2-Opt9`, `mu_cap = 4`), `tags-87-h256` (`W1a`, `mu_cap = 1`), and
/// `legacy-124-h256` (`9,997 B / 199 ops`).
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
#[test]
fn v050_pure_sha256_derivation_scripts_and_spends() {
    use bitcoin::hashes::Hash;
    use lygos_qsb::legacy_h256::{self, LegacyH256Lock};
    use lygos_qsb::proven;
    use lygos_qsb::search::{self, Control, Options, Outcome};
    use lygos_qsb::spend::{EpochWidth, SpendMode};
    use lygos_qsb::tags_h256::{self, GrindSlot, TagsH256Lock};

    // 1. Epoch widths and receive-v1 boundary.
    assert_eq!(
        EpochWidth::for_kind(LockKind::Tags79H256Turbo),
        EpochWidth::Bits20
    );
    assert_eq!(
        EpochWidth::for_kind(LockKind::Tags85H256),
        EpochWidth::Bits28
    );
    assert_eq!(
        EpochWidth::for_kind(LockKind::Tags87H256),
        EpochWidth::Bits28
    );
    assert_eq!(
        EpochWidth::for_kind(LockKind::Legacy124H256),
        EpochWidth::Bits28
    );
    for kind in [
        LockKind::Tags79H256Turbo,
        LockKind::Tags85H256,
        LockKind::Tags87H256,
        LockKind::Legacy124H256,
    ] {
        assert!(!kind.supports_receive(), "{kind}");
    }

    // 2. Deterministic production derivation & constant body embedding for all 4 pure-SHA-256 kinds.
    let v = vectors();
    let seed = hex::decode(v["derivation"][1]["seed"].as_str().unwrap()).unwrap();
    let s21 = derive::slip21_key(&seed);

    assert_eq!(
        derive::vault_label(Network::Mainnet, LockKind::Tags79H256Turbo, 0).unwrap(),
        "pqsb/mainnet/tags-79-h256-turbo/79/v1/vault/0"
    );
    assert_eq!(
        derive::vault_label(Network::Mainnet, LockKind::Tags85H256, 0).unwrap(),
        "pqsb/mainnet/tags-85-h256/85/v1/vault/0"
    );
    assert_eq!(
        derive::vault_label(Network::Mainnet, LockKind::Tags87H256, 0).unwrap(),
        "pqsb/mainnet/tags-87-h256/87/v1/vault/0"
    );
    assert_eq!(
        derive::vault_label(Network::Mainnet, LockKind::Legacy124H256, 0).unwrap(),
        "pqsb/mainnet/legacy-h256/124/v1/vault/0"
    );

    let body_start = 35 + tags_h256::N_POOL * 33;

    let VaultLock::TagsH256(turbo_prod) =
        VaultLock::derive(&s21, Network::Mainnet, LockKind::Tags79H256Turbo, 0).unwrap()
    else {
        panic!("expected TagsH256 for tags-79-h256-turbo");
    };
    assert_eq!(turbo_prod.public().script.len(), tags_h256::SCRIPT_BYTES);
    tags_h256::assert_zero_ripemd(&turbo_prod.public().script).unwrap();
    assert_eq!(
        turbo_prod.proven_script_pubkey().unwrap().as_slice(),
        turbo_prod.public().script_pubkey().as_slice()
    );
    assert_eq!(
        &turbo_prod.public().script[body_start..body_start + tags_h256::BODY_BYTES],
        &proven::TAGS79_H256_TURBO_BODY[..]
    );

    let VaultLock::TagsH256(h85_prod) =
        VaultLock::derive(&s21, Network::Mainnet, LockKind::Tags85H256, 0).unwrap()
    else {
        panic!("expected TagsH256 for tags-85-h256");
    };
    assert_eq!(h85_prod.public().script.len(), tags_h256::SCRIPT_BYTES);
    tags_h256::assert_zero_ripemd(&h85_prod.public().script).unwrap();
    assert_eq!(
        h85_prod.proven_script_pubkey().unwrap().as_slice(),
        h85_prod.public().script_pubkey().as_slice()
    );
    assert_eq!(
        &h85_prod.public().script[body_start..body_start + tags_h256::BODY_BYTES],
        &proven::TAGS85_H256_BODY[..]
    );
    assert_eq!(h85_prod.public().layout.tight_gate(), 6);
    assert_eq!(h85_prod.public().layout.second_gate(), Some(8));
    assert_eq!(h85_prod.public().layout.mu_cap, 4);

    let VaultLock::TagsH256(h87_prod) =
        VaultLock::derive(&s21, Network::Mainnet, LockKind::Tags87H256, 0).unwrap()
    else {
        panic!("expected TagsH256 for tags-87-h256");
    };
    assert_eq!(h87_prod.public().script.len(), tags_h256::SCRIPT_BYTES);
    tags_h256::assert_zero_ripemd(&h87_prod.public().script).unwrap();
    assert_eq!(
        h87_prod.proven_script_pubkey().unwrap().as_slice(),
        h87_prod.public().script_pubkey().as_slice()
    );
    assert_eq!(
        &h87_prod.public().script[body_start..body_start + tags_h256::BODY_BYTES],
        &proven::TAGS87_H256_BODY[..]
    );
    assert_eq!(h87_prod.public().layout.tight_gate(), 6);
    assert_eq!(h87_prod.public().layout.second_gate(), Some(8));
    assert_eq!(h87_prod.public().layout.mu_cap, 1);

    let VaultLock::LegacyH256(leg_prod) =
        VaultLock::derive(&s21, Network::Mainnet, LockKind::Legacy124H256, 0).unwrap()
    else {
        panic!("expected LegacyH256 for legacy-124-h256");
    };
    assert_eq!(leg_prod.public().script.len(), legacy_h256::SCRIPT_BYTES);
    assert_eq!(
        lygos_qsb::script::count_ops(&leg_prod.public().script).unwrap(),
        legacy_h256::SCRIPT_OPS
    );
    legacy_h256::assert_zero_ripemd_sha1(&leg_prod.public().script).unwrap();

    let dest = TxOut {
        value: Amount::from_sat(490_000),
        script_pubkey: ScriptBuf::from_bytes([0x00, 0x14].into_iter().chain([0x42; 20]).collect()),
    };
    let dest_scripts: [&[u8]; 1] = [dest.script_pubkey.as_bytes()];

    // 3. REAL production-length `tags-79-h256-turbo` (W1a N=91) spend verified by gate + Core 26.0!
    let turbo_spk = turbo_prod.public().script_pubkey();
    let turbo_funding = Funding::unverified(
        OutPoint {
            txid: Txid::from_byte_array([0x79; 32]),
            vout: 0,
        },
        TxOut {
            value: Amount::from_sat(500_000),
            script_pubkey: ScriptBuf::from_bytes(turbo_spk.clone()),
        },
    );
    let turbo_tpl = SpendTemplate::for_kind(
        LockKind::Tags79H256Turbo,
        &turbo_funding,
        vec![dest.clone()],
    )
    .unwrap()
    .with_mode(SpendMode::TwoLevel)
    .unwrap();
    assert_eq!(turbo_tpl.width(), EpochWidth::Bits20);
    let turbo_seed = [0x79u8; 32];
    let turbo_base = turbo_tpl.tx_with(&[0u8; 32], 0);
    let turbo_found = tags_h256::grind(
        &turbo_prod,
        &turbo_base,
        0,
        turbo_funding.amount(),
        &turbo_seed,
        GrindSlot::Mode5LockTime,
        &Control::new(),
        std::thread::available_parallelism().map_or(4, std::num::NonZeroUsize::get),
    )
    .unwrap();
    assert_eq!(
        turbo_found.tx,
        turbo_tpl.tx_at(&SearchSeed::saved(turbo_seed), turbo_found.k),
    );
    let turbo_signed = turbo_prod
        .assemble_as(
            &turbo_found.tx,
            &turbo_funding,
            &turbo_found.sol,
            SpendMode::TwoLevel,
        )
        .unwrap();
    gate::verify_tags_h256_as(
        turbo_prod.public(),
        &turbo_funding,
        &turbo_signed,
        SpendMode::TwoLevel,
    )
    .unwrap();
    let turbo_picks: Vec<(usize, i8)> = turbo_found
        .sol
        .entries
        .into_iter()
        .zip(turbo_found.sol.signs)
        .collect();
    assert!(gate::tags_h256_discloses_picks(
        &turbo_prod.public().layout,
        &turbo_signed,
        turbo_funding.amount(),
        &turbo_picks,
    ));
    assert!(turbo_signed.vsize() as u64 <= turbo_prod.public().spend_vsize(&dest_scripts));
    bitcoinconsensus::verify_with_flags(
        &turbo_spk,
        turbo_funding.amount(),
        &serialize(&turbo_signed),
        None,
        0,
        bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
    )
    .unwrap();

    // Confirm search::tags_h256 finds the exact same production-length tags-79-h256-turbo spend.
    let turbo_ep0 = lygos_qsb::job::tags_h256_epoch_job(
        &turbo_prod,
        &turbo_tpl,
        &SearchSeed::saved(turbo_seed),
        0,
    )
    .unwrap();
    let turbo_ckp = search::Checkpoint {
        job: turbo_ep0.id(),
        mode: SpendMode::TwoLevel,
        width: Some(EpochWidth::Bits20),
        next_k: turbo_found.k.saturating_sub(64),
        stage: None,
        done: 0,
    };
    let Outcome::Found(turbo_searched) = search::tags_h256(
        &turbo_prod,
        &turbo_tpl,
        &SearchSeed::saved(turbo_seed),
        Some(&turbo_ckp),
        &Control::new(),
        &Options {
            threads: 2,
            nonce_batch: 4_096,
            subset_batch: 4_096,
            max_nonces: turbo_found.k + 128,
        },
    )
    .unwrap() else {
        panic!("expected search::tags_h256 to confirm production tags-79-h256-turbo spend");
    };
    assert_eq!(turbo_searched.k, turbo_found.k);
    assert_eq!(turbo_searched.sol, turbo_found.sol);
    assert_eq!(turbo_searched.tx, turbo_found.tx);

    // 4. Deterministic `tags-85-h256` (W2-Opt9) and `tags-87-h256` (W1a) test-length spends:
    //    grind + search::tags_h256 + gate + Core 26.0 agreement.
    for (fill, kind, layout) in [
        (0xa4u8, LockKind::Tags85H256, test_lengths::tags_85_h256()),
        (0xa3u8, LockKind::Tags87H256, test_lengths::tags_h256()),
    ] {
        let lock = TagsH256Lock::from_key(&VaultKey([fill; 32]), layout).unwrap();
        let spk = lock.public().script_pubkey();
        let fu = Funding::unverified(
            OutPoint {
                txid: Txid::from_byte_array([fill; 32]),
                vout: 1,
            },
            TxOut {
                value: Amount::from_sat(500_000),
                script_pubkey: ScriptBuf::from_bytes(spk.clone()),
            },
        );
        let tpl = SpendTemplate::for_kind(kind, &fu, vec![dest.clone()])
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap();
        assert_eq!(tpl.width(), EpochWidth::Bits28);
        let s = [fill ^ 0x55; 32];
        let base = tpl.tx_with(&[0u8; 32], 0);
        let found = tags_h256::grind(
            &lock,
            &base,
            0,
            fu.amount(),
            &s,
            GrindSlot::Mode5LockTime,
            &Control::new(),
            1,
        )
        .unwrap();
        let Outcome::Found(searched) = search::tags_h256(
            &lock,
            &tpl,
            &SearchSeed::saved(s),
            None,
            &Control::new(),
            &Options {
                threads: 2,
                nonce_batch: 65_536,
                subset_batch: 65_536,
                max_nonces: 1 << 22,
            },
        )
        .unwrap() else {
            panic!("expected search::tags_h256 to find a spend for {kind}");
        };
        assert_eq!(searched.k, found.k);
        assert_eq!(searched.sol, found.sol);
        assert_eq!(searched.tx, found.tx);
        let signed = lock
            .assemble_as(&found.tx, &fu, &found.sol, SpendMode::TwoLevel)
            .unwrap();
        gate::verify_tags_h256_as(lock.public(), &fu, &signed, SpendMode::TwoLevel).unwrap();
        let picks: Vec<(usize, i8)> = found.sol.entries.into_iter().zip(found.sol.signs).collect();
        assert!(gate::tags_h256_discloses_picks(
            &lock.public().layout,
            &signed,
            fu.amount(),
            &picks,
        ));
        assert!(signed.vsize() as u64 <= lock.public().spend_vsize(&dest_scripts));
        bitcoinconsensus::verify_with_flags(
            &spk,
            fu.amount(),
            &serialize(&signed),
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .unwrap();
    }

    // 5. Deterministic `legacy-124-h256` test-length spend: reference + search + gate + Core 26.0!
    let lh_layout = test_lengths::legacy_h256();
    let lh_lock = LegacyH256Lock::new(
        lh_layout.clone(),
        derive::fixtures::legacy_h256(&VaultKey([0xb1; 32]), &lh_layout).unwrap(),
    )
    .unwrap();
    let lh_fu = Funding::unverified(
        OutPoint {
            txid: Txid::from_byte_array([0xb1; 32]),
            vout: 0,
        },
        TxOut {
            value: Amount::from_sat(500_000),
            script_pubkey: ScriptBuf::from_bytes(lh_lock.public().script.clone()),
        },
    );
    let lh_tpl = SpendTemplate::for_kind(LockKind::Legacy124H256, &lh_fu, vec![dest]).unwrap();
    let lh_seed = SearchSeed::saved([0xb2; 32]);
    let lh_ref = reference::legacy_h256(&lh_lock, &lh_tpl, &lh_seed, 0, 100_000)
        .unwrap()
        .expect("reference::legacy_h256 must find a test-length spend");
    let Outcome::Found(lh_fast) = search::legacy_h256(
        &lh_lock,
        &lh_tpl,
        &lh_seed,
        None,
        &Control::new(),
        &Options {
            threads: 2,
            nonce_batch: 4_096,
            subset_batch: 4_096,
            max_nonces: 100_000,
        },
    )
    .unwrap() else {
        panic!("search::legacy_h256 must find a spend");
    };
    assert_eq!(lh_fast.k, lh_ref.k);
    assert_eq!(lh_fast.choice, lh_ref.choice);
    let lh_signed = lh_lock
        .assemble(&lh_fast.tx, &lh_fu, &lh_fast.choice)
        .unwrap();
    gate::verify_legacy_h256(lh_lock.public(), &lh_fu, &lh_signed).unwrap();
    bitcoinconsensus::verify_with_flags(
        &lh_lock.public().script,
        lh_fu.amount(),
        &serialize(&lh_signed),
        None,
        0,
        bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
    )
    .unwrap();
}
