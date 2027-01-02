//! Rust bridge for 3-way Lean 4 / Rust `lygos-qsb` / Bitcoin Core 26.0 differential conformance:
//! - `emit-keysets <vectors.json>`: emits `tags-80` `vectors.json` scripts plus fresh key sets.
//! - `emit-spends <vectors.json> [--d80-spend <path>] [--full-group-a]`: emits valid and adversarial
//!   `tags-80` / `tags-test` spends, evaluated under `lygos_qsb::interp::verify_input` (PRE_TAPROOT)
//!   and `bitcoinconsensus::verify_with_flags` (`VERIFY_ALL_PRE_TAPROOT`).
//! - `emit-keysets-h256`: emits fresh derived `tags-79-h256-turbo` (`W1a`), `tags-85-h256`
//!   (`W2-Opt9`), and `tags-87-h256` (`W1a`) key sets (pure-SHA-256 `N = 91, g = 4`, verified
//!   against both `tags_h256` and `proven`).
//! - `emit-spends-h256 [--d79-spend <path>] [--d85-spend <path>] [--d87-spend <path>]`: emits
//!   valid and adversarial `tags-79-h256-turbo`, `tags-85-h256`, and `tags-87-h256` spends
//!   (`OP_HASH256` + `OP_SHA256`, production + test lengths, `0x01` and `0x81`, `m = 5` tag
//!   margin, `OP_15` multisig, preimage & 20-byte `OP_HASH160` substitution attacks).
//! - `grind-d80 [--threads N]`: grinds a production `tags-80` spend fixture.
//! - `grind-d79-h256 [--threads N] [--seed-byte B]`: grinds a production `tags-79-h256-turbo` fixture.
//! - `grind-d85-h256 [--threads N] [--seed-byte B]`: grinds a production `tags-85-h256` fixture.
//! - `grind-d87-h256 [--threads N] [--seed-byte B]`: grinds a production `tags-87-h256` fixture.
//! - `verify-batch`: reads `<spk_hex> <amount> <tx_hex> <input_index>` on stdin and writes
//!   `<interp_bit> <core_bit>` per line.

use std::env;
use std::fs;
use std::io::{self, BufRead, Write};

use bitcoin::absolute::LockTime;
use bitcoin::consensus::{deserialize, serialize};
use bitcoin::hashes::{hash160, ripemd160, sha256, sha256d, Hash};
use bitcoin::transaction::Version;
use bitcoin::{Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Txid, Witness};
use bitcoinconsensus::{verify_with_flags, VERIFY_ALL_PRE_TAPROOT};
use lygos_qsb::derive::{self, VaultKey};
use lygos_qsb::interp::{verify_input, Flags};
use lygos_qsb::kind::{
    test_lengths, Family, Layout, LockKind, TagSchedule, TagsH256Layout, VaultLock,
};
use lygos_qsb::pins::{self, PinsLock};
use lygos_qsb::proven;
use lygos_qsb::script::{decode_num, encode_num};
use lygos_qsb::search::{self, Control, Options, Outcome};
use lygos_qsb::spend::{nonce_at, Funding, SearchSeed, SpendMode, SpendTemplate};
use lygos_qsb::tags::{self, H, N};
use lygos_qsb::tags_h256::{self, GrindSlot, TagsH256Lock, TagsH256Public, TagsH256Solution};
use lygos_qsb::tx::{p2wsh_script_pubkey, SIGHASH_ALL_ANYONECANPAY};
use lygos_qsb::{gate, predicate, reference, Network};
use serde_json::{json, Value};

const SEED: [u8; 32] = [0x6b; 32];

fn pre_taproot_flags() -> Flags {
    Flags {
        taproot: false,
        ..Flags::CONSENSUS
    }
}

fn eval_lygos(tx: &Transaction, spk: &[u8], amount: u64, index: usize) -> bool {
    verify_input(tx, index, spk, amount, pre_taproot_flags()).is_ok()
}

fn eval_core(tx: &Transaction, spk: &[u8], amount: u64, index: usize) -> bool {
    let flags = pre_taproot_flags().consensus_bits();
    assert_eq!(flags, VERIFY_ALL_PRE_TAPROOT);
    verify_with_flags(spk, amount, &serialize(tx), None, index, flags).is_ok()
}

fn funding_outpoint() -> OutPoint {
    OutPoint {
        txid: Txid::from_byte_array([0x12; 32]),
        vout: 1,
    }
}

fn fund(spk: &[u8]) -> Funding {
    Funding::unverified(
        funding_outpoint(),
        TxOut {
            value: Amount::from_sat(100_000),
            script_pubkey: ScriptBuf::from_bytes(spk.to_vec()),
        },
    )
}

fn template() -> SpendTemplate {
    let mut spk = vec![0x00, 0x14];
    spk.extend([0x22; 20]);
    let out = TxOut {
        value: Amount::from_sat(90_000),
        script_pubkey: ScriptBuf::from_bytes(spk),
    };
    SpendTemplate::new(Family::Pins, funding_outpoint(), 100_000, vec![out]).unwrap()
}

fn test_lock(fill: u8) -> PinsLock {
    let layout = test_lengths::tags();
    PinsLock::new(
        layout.clone(),
        derive::fixtures::pins(&VaultKey([fill; 32]), &layout).unwrap(),
    )
    .unwrap()
}

fn group_at(i: usize) -> usize {
    1 + tags::GROUPS + 5 * (H - 1 - i)
}

fn number_at(i: usize) -> usize {
    group_at(i) + 4
}

fn opening_at(i: usize) -> usize {
    group_at(i) + 2
}

fn with_witness(tx: &Transaction, w: &[Vec<u8>]) -> Transaction {
    let mut t = tx.clone();
    t.input[0].witness = Witness::from_slice(w);
    t
}

fn items(tx: &Transaction) -> Vec<Vec<u8>> {
    tx.input[0].witness.iter().map(<[u8]>::to_vec).collect()
}

fn derive_case(c: &Value) -> PinsLock {
    let seed = hex::decode(c["seed"].as_str().unwrap()).unwrap();
    let network = Network::from_label(c["network"].as_str().unwrap()).unwrap();
    let id = c["layout"].as_str().unwrap();
    let layout = match id {
        "tags-test" => test_lengths::tags(),
        _ => match LockKind::from_id(id).unwrap().layout() {
            Layout::Pins(l) => l,
            Layout::Legacy(_) | Layout::LegacyH256(_) | Layout::TagsH256(_) => {
                panic!("expected pins layout")
            }
        },
    };
    let index = u32::try_from(c["index"].as_u64().unwrap()).unwrap();
    let s21 = derive::slip21_key(&seed);
    let pins_layout = Layout::Pins(layout.clone());
    let vk = derive::fixtures::vault_key(&s21, network, &pins_layout, index).unwrap();
    let secrets = derive::fixtures::pins(&vk, &layout).unwrap();
    let lock = PinsLock::new(layout, secrets).unwrap();
    assert_eq!(
        hex::encode(&lock.public().script),
        c["script"].as_str().unwrap(),
        "lygos-qsb script mismatch vs vectors.json"
    );
    lock
}

fn keyset_json(
    label: &str,
    source: &str,
    coms: &[[u8; 20]],
    pubkey: &[u8; 33],
    limits: &[u8],
    script: &[u8],
) -> Value {
    let coms_hex: Vec<String> = coms.iter().map(hex::encode).collect();
    let lims_u64: Vec<u64> = limits.iter().map(|&x| u64::from(x)).collect();
    json!({
        "label": label,
        "source": source,
        "coms": coms_hex,
        "pubkey": hex::encode(pubkey),
        "limits": lims_u64,
        "script": hex::encode(script),
        "script_len": script.len(),
    })
}

fn cmd_emit_keysets(vectors_path: &str) {
    let raw = fs::read_to_string(vectors_path).expect("read vectors.json");
    let v: Value = serde_json::from_str(&raw).expect("parse vectors.json");

    let mut vector_keysets = Vec::new();

    // 1. vectors.json `scripts.level_80` and `scripts.test`
    let s = &v["scripts"];
    let coms: Vec<[u8; 20]> = s["coms"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| {
            hex::decode(c.as_str().unwrap())
                .unwrap()
                .try_into()
                .unwrap()
        })
        .collect();
    let pubkey: [u8; 33] = hex::decode(s["pubkey"].as_str().unwrap())
        .unwrap()
        .try_into()
        .unwrap();
    let d80 = [56u8, 59, 59, 59, 59, 59, 59, 59];
    let dtest = [59u8; 8];

    let (level_80, _) = tags::script_of(&coms, &pubkey, &d80).unwrap();
    assert_eq!(hex::encode(&level_80), s["level_80"].as_str().unwrap());
    vector_keysets.push(keyset_json(
        "vec_scripts_level80",
        "vectors.json:scripts.level_80",
        &coms,
        &pubkey,
        &d80,
        &level_80,
    ));

    let (test_sc, _) = tags::script_of(&coms, &pubkey, &dtest).unwrap();
    assert_eq!(hex::encode(&test_sc), s["test"].as_str().unwrap());
    vector_keysets.push(keyset_json(
        "vec_scripts_test",
        "vectors.json:scripts.test",
        &coms,
        &pubkey,
        &dtest,
        &test_sc,
    ));

    // 2. All 4 derivation cases in vectors.json
    let cases = v["derivation"].as_array().unwrap();
    for (idx, c) in cases.iter().enumerate() {
        let lock = derive_case(c);
        let p = lock.public();
        let label = format!("vec_deriv_{idx}");
        let source = format!(
            "vectors.json:derivation[{idx}] ({})",
            c["label"].as_str().unwrap()
        );
        vector_keysets.push(keyset_json(
            &label,
            &source,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            &p.script,
        ));
    }

    // 3. Fresh certificate key sets from Lygos Rust builder (for Lean kernel theorems)
    let mut fresh_cert_keysets = Vec::new();

    // 3a. VaultLock::derive mainnet tags-80 index 0 (fresh seed 0x42..)
    {
        let seed: Vec<u8> = (0u8..64)
            .map(|i| i.wrapping_mul(37).wrapping_add(0x42))
            .collect();
        let s21 = derive::slip21_key(&seed);
        let VaultLock::Pins(lock) =
            VaultLock::derive(&s21, Network::Mainnet, LockKind::Tags80, 0).unwrap()
        else {
            panic!("expected pins lock");
        };
        let p = lock.public();
        fresh_cert_keysets.push(keyset_json(
            "fresh_rust_tags80_mainnet_0",
            "VaultLock::derive(fresh_seed_0x42, Mainnet, Tags80, 0)",
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            &p.script,
        ));
    }

    // 3b. VaultLock::derive signet tags-80 index 7 (fresh seed 0xa7..)
    {
        let seed: Vec<u8> = (0u8..64)
            .map(|i| i.wrapping_mul(53).wrapping_add(0xa7))
            .collect();
        let s21 = derive::slip21_key(&seed);
        let VaultLock::Pins(lock) =
            VaultLock::derive(&s21, Network::Signet, LockKind::Tags80, 7).unwrap()
        else {
            panic!("expected pins lock");
        };
        let p = lock.public();
        fresh_cert_keysets.push(keyset_json(
            "fresh_rust_tags80_signet_7",
            "VaultLock::derive(fresh_seed_0xa7, Signet, Tags80, 7)",
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            &p.script,
        ));
    }

    // 3c. Direct tags::script_of with adversarial opcode bytes embedded in every commitment
    // (0x78=OP_OVER, 0xab=OP_CODESEPARATOR, 0x7a=OP_ROLL, 0x6f=OP_3DUP, 0x00, 0xff)
    {
        let syn_coms: Vec<[u8; 20]> = (0..N)
            .map(|i| {
                let mut c = [0u8; 20];
                c[0] = i as u8;
                c[1] = 0x78; // OP_OVER
                c[2] = 0xab; // OP_CODESEPARATOR
                c[3] = 0x7a; // OP_ROLL
                c[4] = 0x6f; // OP_3DUP
                c[18] = 0xff;
                c[19] = (N - 1 - i) as u8;
                c
            })
            .collect();
        let mut syn_pub = [0u8; 33];
        syn_pub[0] = 0x02;
        for (k, b) in syn_pub[1..].iter_mut().enumerate() {
            *b = (k as u8).wrapping_mul(11).wrapping_add(3);
        }
        let (sc, _) = tags::script_of(&syn_coms, &syn_pub, &d80).unwrap();
        fresh_cert_keysets.push(keyset_json(
            "fresh_rust_tags80_opcode_bytes",
            "tags::script_of(opcode-byte commitments, 0x02.. pubkey, D80)",
            &syn_coms,
            &syn_pub,
            &d80,
            &sc,
        ));
    }

    // 4. Extra fresh dynamic key sets (for --emit-tags80 runtime cross-check)
    let mut dynamic_keysets = Vec::new();
    let networks = [
        Network::Mainnet,
        Network::Testnet4,
        Network::Signet,
        Network::Regtest,
    ];
    for idx in 0u32..20 {
        let seed: Vec<u8> = (0u8..32)
            .map(|b| {
                b.wrapping_mul(17)
                    .wrapping_add((idx as u8).wrapping_mul(29))
            })
            .collect();
        let s21 = derive::slip21_key(&seed);
        let net = networks[(idx as usize) % networks.len()];
        let VaultLock::Pins(lock) = VaultLock::derive(&s21, net, LockKind::Tags80, idx).unwrap()
        else {
            panic!("expected pins lock");
        };
        let p = lock.public();
        dynamic_keysets.push(keyset_json(
            &format!("dyn_tags80_{idx}"),
            &format!("VaultLock::derive(seed_{idx}, {net:?}, Tags80, {idx})"),
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            &p.script,
        ));
    }
    // Also 5 fresh tags-test locks and 2 custom-limit tags scripts
    for fill in 1u8..=5 {
        let lock = test_lock(fill);
        let p = lock.public();
        dynamic_keysets.push(keyset_json(
            &format!("dyn_tags_test_{fill}"),
            &format!("PinsLock(test_lengths::tags(), fill={fill})"),
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            &p.script,
        ));
    }
    for (tag, custom_d) in [
        ("dyn_custom_55_58", [55u8, 58, 59, 59, 59, 59, 59, 59]),
        ("dyn_custom_54_60", [54u8, 56, 57, 58, 59, 60, 58, 55]),
    ] {
        let lock = test_lock(9);
        let p = lock.public();
        let (sc, _) = tags::script_of(&p.coms, &p.pubkey, &custom_d).unwrap();
        dynamic_keysets.push(keyset_json(
            tag,
            "tags::script_of(custom limits)",
            &p.coms,
            &p.pubkey,
            &custom_d,
            &sc,
        ));
    }

    let out = json!({
        "vectors_json": vector_keysets,
        "fresh_cert_keysets": fresh_cert_keysets,
        "dynamic_keysets": dynamic_keysets,
    });
    println!("{}", serde_json::to_string(&out).unwrap());
}

fn raw_solution(
    lock: &PinsLock,
    scalars: &[lygos_qsb::u256::U256],
    tx: &Transaction,
    amount: u64,
) -> Option<Vec<(usize, i8)>> {
    let dig = lock.public().digests(tx, amount).ok()?;
    let table = lock.table();
    let mut sol = Vec::new();
    for (i, d) in lock.public().layout.d.iter().enumerate() {
        let (a, l) = predicate::bounds(*d).ok()?;
        let id = predicate::lookup(&table, &predicate::distance(&dig[i + 1], &dig[i]), &a, &l)?;
        sol.push(predicate::id_parts(id));
    }
    let entries: Vec<usize> = sol.iter().map(|x| x.0).collect();
    let mut e = entries.clone();
    e.sort_unstable();
    e.dedup();
    (e.len() == H
        && sol.iter().enumerate().all(|(i, (j, s))| {
            predicate::items(&dig[i + 1], &dig[i], &scalars[*j], *s)
                .ok()
                .flatten()
                .is_some()
        }))
    .then_some(sol)
}

fn raw_witness(
    fill: u8,
    lock: &PinsLock,
    tx: &Transaction,
    sol: &[(usize, i8)],
    tg: &[usize],
    numbers: &[usize],
) -> Vec<Vec<u8>> {
    let secrets = derive::fixtures::pins(&VaultKey([fill; 32]), &lock.public().layout).unwrap();
    let dig = lock.public().digests(tx, 100_000).unwrap();
    let mut out = vec![lygos_qsb::ec::sign(&secrets.key, dig.last().unwrap()).unwrap()];
    for t in tg {
        let opening = derive::opening(&secrets.scalars[*t]);
        out.push(sha256::Hash::hash(&opening).to_byte_array().to_vec());
    }
    for i in (0..H).rev() {
        let (entry, sign) = sol[i];
        let scalar = &secrets.scalars[entry];
        let (t, a, b) = predicate::items(&dig[i + 1], &dig[i], scalar, sign)
            .unwrap()
            .unwrap();
        out.extend([
            t,
            a.to_vec(),
            derive::opening(scalar),
            b.to_vec(),
            encode_num(numbers[i] as i64),
        ]);
    }
    out.push(lock.public().script.clone());
    out
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for p in permutations(n - 1) {
        for at in 0..=p.len() {
            let mut q = p.clone();
            q.insert(at, n - 1);
            out.push(q);
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn emit_case(
    out: &mut impl Write,
    category: &str,
    name: &str,
    expected_valid: bool,
    spk: &[u8],
    amount: u64,
    tx: &Transaction,
    input_index: usize,
) {
    let lygos_ok = eval_lygos(tx, spk, amount, input_index);
    let core_ok = eval_core(tx, spk, amount, input_index);
    let rec = json!({
        "category": category,
        "name": name,
        "expected_valid": expected_valid,
        "spk": hex::encode(spk),
        "amount": amount,
        "tx": hex::encode(serialize(tx)),
        "input_index": input_index,
        "lygos_interp": lygos_ok,
        "libbitcoinconsensus": core_ok,
    });
    writeln!(out, "{}", serde_json::to_string(&rec).unwrap()).unwrap();
}

fn cmd_emit_spends(vectors_path: &str, d80_spend_path: Option<&str>, full_group_a: bool) {
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());

    let raw = fs::read_to_string(vectors_path).expect("read vectors.json");
    let v: Value = serde_json::from_str(&raw).expect("parse vectors.json");
    let cases = v["derivation"].as_array().unwrap();

    // 0. Recorded production-length tags-80 (D = [56, 59*7]) honest spend fixture + mutations
    if let Some(d80_path) = d80_spend_path {
        let d80_raw = fs::read_to_string(d80_path).expect("read tags80_d80_spend.json");
        let d80: Value = serde_json::from_str(&d80_raw).expect("parse tags80_d80_spend.json");
        let spk = hex::decode(d80["script_pubkey"].as_str().unwrap()).unwrap();
        let amount = d80["amount"].as_u64().unwrap();
        let tx: Transaction =
            deserialize(&hex::decode(d80["tx"].as_str().unwrap()).unwrap()).unwrap();
        emit_case(
            &mut out,
            "valid_d80_production",
            "recorded_d80_signet_7_spend",
            true,
            &spk,
            amount,
            &tx,
            0,
        );
        // Targeted adversarial mutations on the real production-length D80 spend
        let w = items(&tx);
        {
            // Flip a bit in T_0 (56-byte signature)
            let mut m = w.clone();
            let t0 = group_at(0);
            assert_eq!(m[t0].len(), 56, "D80 T_0 must be 56 bytes");
            let mid = m[t0].len() / 2;
            m[t0][mid] ^= 0x01;
            emit_case(
                &mut out,
                "adv_d80_production",
                "d80_flip_T0_bit",
                false,
                &spk,
                amount,
                &with_witness(&tx, &m),
                0,
            );
        }
        {
            // Swap two tags
            let mut m = w.clone();
            m.swap(1, 2);
            emit_case(
                &mut out,
                "adv_d80_production",
                "d80_swap_tags_1_2",
                false,
                &spk,
                amount,
                &with_witness(&tx, &m),
                0,
            );
        }
        {
            // Perturb witness number at position 0
            let mut m = w.clone();
            let at = number_at(0);
            let honest = decode_num(&m[at]);
            m[at] = encode_num(if honest > 0 { honest - 1 } else { honest + 1 });
            emit_case(
                &mut out,
                "adv_d80_production",
                "d80_perturb_w0",
                false,
                &spk,
                amount,
                &with_witness(&tx, &m),
                0,
            );
        }
        {
            // Perturb OP_RETURN nonce (changes BIP-143 hashOutputs)
            let mut moved = tx.clone();
            let last_out = moved.output.last_mut().unwrap();
            let mut sb = last_out.script_pubkey.to_bytes();
            let last_idx = sb.len() - 1;
            sb[last_idx] ^= 0x01;
            last_out.script_pubkey = ScriptBuf::from_bytes(sb);
            emit_case(
                &mut out,
                "adv_d80_production",
                "d80_nonce_flip",
                false,
                &spk,
                amount,
                &moved,
                0,
            );
        }
    }

    // 1. Valid archived spends from vectors.json (2 cases)
    for (idx, s) in v["spends"].as_array().unwrap().iter().enumerate() {
        let c_idx = usize::try_from(s["case"].as_u64().unwrap()).unwrap();
        let lock = derive_case(&cases[c_idx]);
        let spk = lock.public().script_pubkey();
        let amount = s["amount"].as_u64().unwrap();
        let tx: Transaction =
            deserialize(&hex::decode(s["tx"].as_str().unwrap()).unwrap()).unwrap();
        emit_case(
            &mut out,
            "valid_vectors_json",
            &format!("vectors_spend_{idx}"),
            true,
            &spk,
            amount,
            &tx,
            0,
        );
    }

    // 2. Freshly searched & assembled valid spends across 5 distinct vaults
    type BaseSpend = (u8, PinsLock, Transaction, Vec<(usize, i8)>, u64);
    let tpl = template();
    let seed = SearchSeed::saved(SEED);
    let mut base_spends: Vec<BaseSpend> = Vec::new();
    for fill in [1u8, 2, 3, 4, 7] {
        let lock = test_lock(fill);
        let found = reference::pins(&lock, &tpl, &seed, 0, 100_000)
            .unwrap()
            .expect("spend at test lengths");
        let spk = lock.public().script_pubkey();
        let f = fund(&spk);
        let signed = lock.assemble(&found.tx, &f, &found.sol).unwrap();
        assert!(gate::verify_pins(lock.public(), &f, &signed).is_ok());
        emit_case(
            &mut out,
            "valid_fresh_spends",
            &format!("fresh_spend_fill_{fill}"),
            true,
            &spk,
            tpl.amount,
            &signed,
            0,
        );
        base_spends.push((fill, lock, signed, found.sol, found.k));
    }

    // 3. Over-cap valid consensus spend (arrangements > 1, refused by signer gate, accepted by consensus)
    {
        let fill = 2u8;
        let lock = test_lock(fill);
        let scalars = derive::fixtures::pins(&VaultKey([fill; 32]), &lock.public().layout)
            .unwrap()
            .scalars
            .clone();
        let spk = lock.public().script_pubkey();
        let mut found_over_cap = false;
        for k in 0..400_000u64 {
            let tx = tpl.tx(&nonce_at(&SEED, k));
            let Some(sol) = raw_solution(&lock, &scalars, &tx, tpl.amount) else {
                continue;
            };
            let entries: Vec<usize> = sol.iter().map(|x| x.0).collect();
            if let Some((tg, w)) = tags::solve_tags(N, &entries) {
                if tags::arrangements(N, &entries, &tg, 1) > 1 {
                    let t = with_witness(&tx, &raw_witness(fill, &lock, &tx, &sol, &tg, &w));
                    emit_case(
                        &mut out,
                        "valid_over_cap",
                        &format!("over_cap_k_{k}"),
                        true,
                        &spk,
                        tpl.amount,
                        &t,
                        0,
                    );
                    found_over_cap = true;
                    break;
                }
            }
        }
        assert!(found_over_cap, "no over-cap spend found");
    }

    // 4. Valid non-minimal CScriptNum witness numbers (accepted under PRE_TAPROOT since no MINIMALDATA)
    {
        let (_, lock, signed, _, _) = &base_spends[0];
        let spk = lock.public().script_pubkey();
        let w = items(signed);
        for (pos, pad_bytes) in [(0usize, 1usize), (3usize, 2usize), (7usize, 1usize)] {
            let at = number_at(pos);
            let mut enc = w[at].clone();
            if enc.len() + pad_bytes <= 4 {
                // Non-minimal positive padding: append zeros while keeping sign bit 0
                let had_sign_pad = enc.last().is_some_and(|&b| b == 0x00);
                if !had_sign_pad && enc.last().is_some_and(|&b| (b & 0x80) != 0) {
                    // unreachable for valid positive encode_num, but keep safe
                    continue;
                }
                enc.extend(std::iter::repeat_n(0x00, pad_bytes));
                let mut m = w.clone();
                m[at] = enc;
                let t = with_witness(signed, &m);
                emit_case(
                    &mut out,
                    "valid_nonminimal_num",
                    &format!("nonminimal_pos_{pos}_pad_{pad_bytes}"),
                    true,
                    &spk,
                    tpl.amount,
                    &t,
                    0,
                );
            }
        }
    }

    // 5. Adversarial: single-bit flip in every one of the 44 witness items
    {
        let (_, lock, signed, _, _) = &base_spends[0];
        let spk = lock.public().script_pubkey();
        let w = items(signed);
        for (i, item) in w.iter().enumerate().take(w.len() - 1) {
            let mut m = w.clone();
            if item.is_empty() {
                m[i] = vec![1];
            } else {
                m[i][item.len() / 2] ^= 0x01;
            }
            let t = with_witness(signed, &m);
            emit_case(
                &mut out,
                "adv_single_bit_witness",
                &format!("flip_item_{i}"),
                false,
                &spk,
                tpl.amount,
                &t,
                0,
            );
        }
        // Tag swaps
        for (a, b) in [(1usize, 2usize), (1, 3), (2, 3)] {
            let mut m = w.clone();
            m.swap(a, b);
            emit_case(
                &mut out,
                "adv_tag_swaps",
                &format!("swap_tags_{a}_{b}"),
                false,
                &spk,
                tpl.amount,
                &with_witness(signed, &m),
                0,
            );
        }
        // Nonce mismatch
        for delta in [1u64, 2] {
            let moved = with_witness(&tpl.tx(&nonce_at(&SEED, base_spends[0].4 + delta)), &w);
            emit_case(
                &mut out,
                "adv_nonce_mismatch",
                &format!("nonce_plus_{delta}"),
                false,
                &spk,
                tpl.amount,
                &moved,
                0,
            );
        }
    }

    // 6. Adversarial: full witness-number sweep for every position (-1..=170, excluding honest)
    {
        let (_, lock, signed, _, _) = &base_spends[0];
        let spk = lock.public().script_pubkey();
        let w = items(signed);
        for i in 0..H {
            let at = number_at(i);
            let honest = decode_num(&w[at]);
            for val in -1..=170i64 {
                if val == honest {
                    continue;
                }
                let mut m = w.clone();
                m[at] = encode_num(val);
                let t = with_witness(signed, &m);
                emit_case(
                    &mut out,
                    "adv_number_sweep",
                    &format!("pos_{i}_val_{val}"),
                    false,
                    &spk,
                    tpl.amount,
                    &t,
                    0,
                );
            }
        }
    }

    // 7. Adversarial: CScriptNum / OP_SUB / OP_ABS edge cases
    {
        let (_, lock, signed, _, _) = &base_spends[0];
        let spk = lock.public().script_pubkey();
        let w = items(signed);
        let edge_nums: &[(&str, Vec<u8>)] = &[
            ("5byte_overflow", vec![0x01, 0x00, 0x00, 0x00, 0x00]),
            ("neg_zero", vec![0x80]),
            ("neg_zero_4b", vec![0x00, 0x00, 0x00, 0x80]),
            ("neg_one", vec![0x81]),
            ("min_i31", vec![0xff, 0xff, 0xff, 0xff]), // -(2^31 - 1)
            ("max_i31", vec![0xff, 0xff, 0xff, 0x7f]), // +(2^31 - 1)
        ];
        for (label, bytes) in edge_nums {
            for pos in [0usize, 2, 3, 6, 7] {
                let mut m = w.clone();
                m[number_at(pos)] = bytes.clone();
                emit_case(
                    &mut out,
                    "adv_script_num_edge",
                    &format!("pos_{pos}_{label}"),
                    false,
                    &spk,
                    tpl.amount,
                    &with_witness(signed, &m),
                    0,
                );
            }
        }
        // OP_SUB 5-byte overflow fed into OP_ABS -> OP_ROLL (group B: w5 = +max_i31, w2 = -max_i31)
        {
            let mut m = w.clone();
            m[number_at(5)] = vec![0xff, 0xff, 0xff, 0x7f];
            m[number_at(2)] = vec![0xff, 0xff, 0xff, 0xff];
            emit_case(
                &mut out,
                "adv_script_num_edge",
                "groupB_sub_overflow_abs",
                false,
                &spk,
                tpl.amount,
                &with_witness(signed, &m),
                0,
            );
        }
        // OP_SUB 5-byte overflow in group A (w6 - w1 + w0): w6 = +max_i31, w1 = -max_i31
        {
            let mut m = w.clone();
            m[number_at(6)] = vec![0xff, 0xff, 0xff, 0x7f];
            m[number_at(1)] = vec![0xff, 0xff, 0xff, 0xff];
            emit_case(
                &mut out,
                "adv_script_num_edge",
                "groupA_sub_overflow",
                false,
                &spk,
                tpl.amount,
                &with_witness(signed, &m),
                0,
            );
        }
    }

    // 8. Adversarial: real tags-80 (D = [56, 59*7]) script with tags-test witness (|T_0|=59 != 56) & mutations
    {
        let (_, lock_test, signed_test, _, _) = &base_spends[0];
        let p = lock_test.public();
        let d80 = [56u8, 59, 59, 59, 59, 59, 59, 59];
        let (script80, _) = tags::script_of(&p.coms, &p.pubkey, &d80).unwrap();
        let spk80 = p2wsh_script_pubkey(&script80);
        let mut w = items(signed_test);
        *w.last_mut().unwrap() = script80.clone();
        // 8a. Untouched T_0 (59 bytes != 56)
        emit_case(
            &mut out,
            "adv_tags80_d56_reject",
            "tags80_d56_with_59B_T0",
            false,
            &spk80,
            tpl.amount,
            &with_witness(signed_test, &w),
            0,
        );
        // 8b. Truncated T_0 to 56 bytes (passes OP_SIZE 56, fails BIP66/ECDSA)
        {
            let mut m = w.clone();
            let t0_idx = group_at(0);
            m[t0_idx].truncate(56);
            emit_case(
                &mut out,
                "adv_tags80_d56_reject",
                "tags80_d56_truncated_T0",
                false,
                &spk80,
                tpl.amount,
                &with_witness(signed_test, &m),
                0,
            );
        }
        // 8c. Out-of-pool roll on real tags-80 script
        {
            let mut m = w.clone();
            m[number_at(0)] = encode_num(115);
            m[number_at(6)] = encode_num(116 + decode_num(&w[number_at(1)]) - 115);
            emit_case(
                &mut out,
                "adv_tags80_d56_reject",
                "tags80_d56_groupA_pos0_past_pool",
                false,
                &spk80,
                tpl.amount,
                &with_witness(signed_test, &m),
                0,
            );
        }
    }

    // 9. Adversarial: witness shape / CLEANSTACK / BIP 66 / invalid pubkey
    {
        let (_, lock, signed, _, _) = &base_spends[0];
        let spk = lock.public().script_pubkey();
        let w = items(signed);
        // Empty witness
        emit_case(
            &mut out,
            "adv_witness_shape",
            "empty_witness",
            false,
            &spk,
            tpl.amount,
            &with_witness(signed, &[]),
            0,
        );
        // Missing sig_ord (43 args + script = 44 total)
        {
            let mut m = w.clone();
            m.remove(0);
            emit_case(
                &mut out,
                "adv_witness_shape",
                "missing_ord_sig_43",
                false,
                &spk,
                tpl.amount,
                &with_witness(signed, &m),
                0,
            );
        }
        // Extra bottom item (45 args + script = 46 total -> CLEANSTACK fail)
        {
            let mut m = w.clone();
            m.insert(0, vec![0x01]);
            emit_case(
                &mut out,
                "adv_witness_shape",
                "extra_bottom_item_cleanstack",
                false,
                &spk,
                tpl.amount,
                &with_witness(signed, &m),
                0,
            );
        }
        // Extra top item (before script)
        {
            let mut m = w.clone();
            let last = m.len() - 1;
            m.insert(last, vec![0x01]);
            emit_case(
                &mut out,
                "adv_witness_shape",
                "extra_top_item",
                false,
                &spk,
                tpl.amount,
                &with_witness(signed, &m),
                0,
            );
        }
        // Non-strict DER sig_ord (appending extra zero inside sig breaks length byte -> BIP66 abort)
        {
            let mut m = w.clone();
            m[0].push(0x01);
            emit_case(
                &mut out,
                "adv_witness_shape",
                "nonstrict_der_ord_sig",
                false,
                &spk,
                tpl.amount,
                &with_witness(signed, &m),
                0,
            );
        }
        // Empty sig_ord (empty sig returns false, script ends with false on stack)
        {
            let mut m = w.clone();
            m[0] = vec![];
            emit_case(
                &mut out,
                "adv_witness_shape",
                "empty_ord_sig",
                false,
                &spk,
                tpl.amount,
                &with_witness(signed, &m),
                0,
            );
        }
        // Invalid pubkey prefix in B_0 (0x05)
        {
            let mut m = w.clone();
            let b0 = group_at(0) + 3;
            m[b0][0] = 0x05;
            emit_case(
                &mut out,
                "adv_witness_shape",
                "invalid_pubkey_prefix_B0",
                false,
                &spk,
                tpl.amount,
                &with_witness(signed, &m),
                0,
            );
        }
    }

    // 10. Adversarial: a_roll_past_the_pool_fails_whatever_it_finds (sampled across all 8 positions, depths, slots)
    {
        let (_, lock, signed, sol, _) = &base_spends[2]; // lock(3)
        let spk = lock.public().script_pubkey();
        let w = items(signed);
        let coms = &lock.public().coms;
        let depths = [101i64, 108, 112, 113, 115, 120, 130, 145, 155, 160];
        let slots = [0usize, 1, 2, 3, 4, 10, 20, 30, 39, 41, 42, 43];
        for i in 0..H {
            let honest = decode_num(&w[number_at(i)]);
            let want = coms[sol[i].0].to_vec();
            for &val in &depths {
                if val == honest {
                    continue;
                }
                for &slot in &slots {
                    if slot == number_at(i) {
                        continue;
                    }
                    let mut m = w.clone();
                    m[number_at(i)] = encode_num(val);
                    m[slot].clone_from(&want);
                    let t = with_witness(signed, &m);
                    emit_case(
                        &mut out,
                        "adv_roll_past_pool",
                        &format!("pos_{i}_d_{val}_slot_{slot}"),
                        false,
                        &spk,
                        tpl.amount,
                        &t,
                        0,
                    );
                }
            }
        }
    }

    // 11. Adversarial: group_a_and_position_0_past_the_pool_fail (EXACT negative-margin -1 <115> OP_PICK case!)
    // Full mode emits all 10,332 pairs (matching tests/tags.rs); default emits a thorough 1,056-case sweep
    // or full when --full-group-a is passed.
    {
        let (_, lock, signed, _, _) = &base_spends[4]; // lock(7)
        let spk = lock.public().script_pubkey();
        let w = items(signed);
        let last = hash160::Hash::hash(&lock.public().coms[N - 1])
            .to_byte_array()
            .to_vec();
        let tag_a = ripemd160::Hash::hash(&w[1]).to_byte_array().to_vec();
        let w1 = decode_num(&w[number_at(1)]);
        let slot_step = if full_group_a { 1usize } else { 3usize };
        for w0 in [115i64, 118] {
            for joined in [116i64, 131, 150] {
                let w6 = joined + w1 - w0;
                for a in (0..w.len() - 1).step_by(slot_step) {
                    for b in (0..w.len() - 1).step_by(slot_step) {
                        if a == b
                            || [a, b]
                                .iter()
                                .any(|x| [number_at(0), number_at(6)].contains(x))
                        {
                            continue;
                        }
                        let mut m = w.clone();
                        m[number_at(0)] = encode_num(w0);
                        m[number_at(6)] = encode_num(w6);
                        m[a].clone_from(&tag_a);
                        m[b].clone_from(&last);
                        let t = with_witness(signed, &m);
                        emit_case(
                            &mut out,
                            "adv_group_a_and_pos0_past_pool",
                            &format!("w0_{w0}_j_{joined}_a_{a}_b_{b}"),
                            false,
                            &spk,
                            tpl.amount,
                            &t,
                            0,
                        );
                    }
                }
            }
        }
    }

    // 12. Adversarial: deterministic PRNG random mutations near honest witness (from tests/tags.rs)
    {
        let (_, lock, signed, _, _) = &base_spends[3]; // lock(4)
        let spk = lock.public().script_pubkey();
        let w = items(signed);
        let coms = &lock.public().coms;
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        for run in 0..500usize {
            let mut m = w.clone();
            for _ in 0..=rng.below(3) {
                let slot = rng.below(w.len() - 1);
                match rng.below(6) {
                    0 => m[number_at(rng.below(H))] = encode_num(rng.below(170) as i64),
                    1 => {
                        let other = rng.below(w.len() - 1);
                        m.swap(slot, other);
                    }
                    2 => m[slot] = coms[rng.below(N)].to_vec(),
                    3 => {
                        let c = rng.below(H);
                        m[slot] = ripemd160::Hash::hash(&w[opening_at(c)])
                            .to_byte_array()
                            .to_vec();
                    }
                    4 => {
                        let c = rng.below(H);
                        m[1 + rng.below(3)] = sha256::Hash::hash(&w[opening_at(c)])
                            .to_byte_array()
                            .to_vec();
                    }
                    _ => m[slot] = hash160::Hash::hash(&w[slot]).to_byte_array().to_vec(),
                }
            }
            if m == w {
                continue;
            }
            emit_case(
                &mut out,
                "adv_random_mutations",
                &format!("rand_mut_{run}"),
                false,
                &spk,
                tpl.amount,
                &with_witness(signed, &m),
                0,
            );
        }
    }

    // 13. Selection-only script: ALL accepted arrangements + sampled rejected pairs on Lean vectors 5, 3, 21
    {
        let openings: Vec<Vec<u8>> = (0..N)
            .map(|e| {
                let mut o = vec![0x30, 0x44];
                o.extend(sha256::Hash::hash(&[e as u8, 0xa5]).to_byte_array());
                o
            })
            .collect();
        let coms: Vec<[u8; 20]> = openings
            .iter()
            .map(|o| hash160::Hash::hash(o).to_byte_array())
            .collect();
        let tag_of = |e: usize| sha256::Hash::hash(&openings[e]).to_byte_array().to_vec();
        let script = tags::selection_script(&coms).unwrap();
        let spk = p2wsh_script_pubkey(&script);
        let base = tpl.tx(&[0; 32]);
        let orders = permutations(H);
        let aims = permutations(3);
        for (vlabel, entries) in [
            ("vec05_1arr", [45usize, 22, 79, 97, 28, 77, 34, 82]),
            ("vec03_2arr", [38, 16, 76, 63, 36, 55, 43, 50]),
            ("vec21_3arr", [55, 53, 8, 30, 11, 70, 54, 7]),
        ] {
            let (tg, _) = tags::solve_tags(N, &entries).unwrap();
            for (n, perm) in orders.iter().enumerate() {
                let order: Vec<usize> = perm.iter().map(|k| entries[*k]).collect();
                for (a_idx, aim) in aims.iter().enumerate() {
                    let shown: Vec<usize> = aim.iter().map(|k| tg[*k]).collect();
                    let (w_nums, model) = tags::run(N, &order, &shown).unwrap();
                    // Emit ALL valid arrangements, plus a deterministic sample of invalid pairs
                    if !model && (n % 1000 != 0 || a_idx != 0) {
                        continue;
                    }
                    let mut wit: Vec<Vec<u8>> = shown.iter().map(|t| tag_of(*t)).collect();
                    for i in (0..H).rev() {
                        wit.extend([openings[order[i]].clone(), encode_num(w_nums[i] as i64)]);
                    }
                    wit.push(script.clone());
                    let t = with_witness(&base, &wit);
                    let cat = if model {
                        "valid_selection_arrangements"
                    } else {
                        "adv_selection_rejected_pairs"
                    };
                    emit_case(
                        &mut out,
                        cat,
                        &format!("{vlabel}_p{n}_a{a_idx}"),
                        model,
                        &spk,
                        1_000,
                        &t,
                        0,
                    );
                }
            }
        }
    }

    out.flush().unwrap();
}

fn cmd_verify_batch() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in stdin.lock().lines() {
        let line = line.expect("read stdin");
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let parts: Vec<&str> = trimmed.split_whitespace().collect();
        if parts.len() != 4 {
            writeln!(out, "? ?").unwrap();
            continue;
        }
        let spk = hex::decode(parts[0]).expect("spk hex");
        let amount: u64 = parts[1].parse().expect("amount");
        let tx_bytes = hex::decode(parts[2]).expect("tx hex");
        let idx: usize = parts[3].parse().expect("index");
        let (interp_ok, core_ok) = match deserialize::<Transaction>(&tx_bytes) {
            Ok(tx) => (
                eval_lygos(&tx, &spk, amount, idx),
                eval_core(&tx, &spk, amount, idx),
            ),
            Err(_) => (false, false),
        };
        writeln!(
            out,
            "{} {}",
            if interp_ok { 1 } else { 0 },
            if core_ok { 1 } else { 0 }
        )
        .unwrap();
    }
    out.flush().unwrap();
}

fn cmd_grind_d80(threads: usize) {
    // Derive the exact signet tags-80 vault certified in Tag113Certificates.lean
    // (`fresh_rust_tags80_signet_7`: seed_i = i*53 + 0xa7, Signet, LockKind::Tags80, index 7).
    let seed: Vec<u8> = (0u8..64)
        .map(|i| i.wrapping_mul(53).wrapping_add(0xa7))
        .collect();
    let s21 = derive::slip21_key(&seed);
    let VaultLock::Pins(lock) =
        VaultLock::derive(&s21, Network::Signet, LockKind::Tags80, 7).expect("derive tags-80")
    else {
        panic!("expected pins lock");
    };
    let pub_lock = lock.public();
    assert_eq!(pub_lock.layout.d, vec![56u8, 59, 59, 59, 59, 59, 59, 59]);
    assert_eq!(pub_lock.cutoff(), 1);
    assert_eq!(pub_lock.script.len(), 2686);

    let spk = pub_lock.script_pubkey();
    let funding_amount: u64 = 100_000;
    let funding_tx = Transaction {
        version: Version::TWO,
        lock_time: LockTime::ZERO,
        input: vec![TxIn {
            previous_output: OutPoint {
                txid: Txid::from_byte_array([0xab; 32]),
                vout: 0,
            },
            script_sig: ScriptBuf::new(),
            sequence: Sequence::ENABLE_RBF_NO_LOCKTIME,
            witness: Witness::new(),
        }],
        output: vec![TxOut {
            value: Amount::from_sat(funding_amount),
            script_pubkey: ScriptBuf::from_bytes(spk.clone()),
        }],
    };
    let funding = Funding::from_tx(&funding_tx, 0).expect("Funding::from_tx");

    let mut pay_spk = vec![0x00, 0x14];
    pay_spk.extend([0x33; 20]);
    let pay_out = TxOut {
        value: Amount::from_sat(90_000),
        script_pubkey: ScriptBuf::from_bytes(pay_spk),
    };
    let tpl = SpendTemplate::for_funding(Family::Pins, &funding, vec![pay_out])
        .expect("SpendTemplate::for_funding");

    let search_seed_bytes = [0x80u8; 32];
    let search_seed = SearchSeed::saved(search_seed_bytes);
    let control = Control::new();
    let opts = Options {
        threads: threads.clamp(1, 8),
        nonce_batch: 1 << 23,
        subset_batch: 1 << 20,
        max_nonces: 1 << 34,
    };

    eprintln!(
        "Grinding real production-length tags-80 (D=[56,59x7]) spend on Signet vault #7 with {} threads...",
        opts.threads
    );
    let t0 = std::time::Instant::now();
    let found = match search::pins(&lock, &tpl, &search_seed, None, &control, &opts)
        .expect("search::pins")
    {
        Outcome::Found(f) => f,
        Outcome::Cancelled(_) => panic!("search cancelled"),
        Outcome::Exhausted(_) => panic!("search exhausted"),
    };
    let elapsed = t0.elapsed().as_secs_f64();
    eprintln!(
        "Found D80 solution at k={} (tries_done={}) in {:.2}s",
        found.k,
        control.done(),
        elapsed
    );

    // Pre-release check + release assembler (includes exact-count/cutoff check + gate::verify_pins)
    lock.check(&found.tx, &funding, &found.sol)
        .expect("lock.check");
    let signed = lock
        .assemble(&found.tx, &funding, &found.sol)
        .expect("lock.assemble");
    let nonce = gate::verify_pins(pub_lock, &funding, &signed).expect("gate::verify_pins");
    assert_eq!(nonce, nonce_at(&search_seed_bytes, found.k));

    // Verify under all Rust & Core verifiers
    let lygos_consensus = eval_lygos(&signed, &spk, funding.amount(), 0);
    let lygos_standard = verify_input(&signed, 0, &spk, funding.amount(), Flags::STANDARD).is_ok();
    let core_consensus = eval_core(&signed, &spk, funding.amount(), 0);
    assert!(lygos_consensus, "lygos_qsb::interp consensus failed");
    assert!(lygos_standard, "lygos_qsb::interp standard failed");
    assert!(core_consensus, "libbitcoinconsensus failed");

    let entries: Vec<usize> = found.sol.iter().map(|(j, _)| *j).collect();
    let signs: Vec<i8> = found.sol.iter().map(|(_, s)| *s).collect();
    let (w_nums, tag_indices) =
        pins::layout_picks(&pub_lock.layout, &entries).expect("layout_picks");
    let arr_count = pins::layout_arrangements(&pub_lock.layout, &entries, &tag_indices);
    let exact_count = tags::arrangements(N, &entries, &tag_indices, 10);
    assert_eq!(arr_count, 1, "expected exact arrangement count 1");
    assert_eq!(exact_count, 1, "expected exact tags::arrangements == 1");

    let dig = pub_lock
        .digests(&signed, funding.amount())
        .expect("digests");
    let w_items = items(&signed);
    assert_eq!(
        w_items.len(),
        45,
        "expected 44 payload items + witness script"
    );
    let payload_max_len = w_items[..44].iter().map(Vec::len).max().unwrap_or(0);
    assert!(payload_max_len <= 80, "payload item > 80 bytes");
    let t_lengths: Vec<usize> = (0..H).map(|i| w_items[group_at(i)].len()).collect();
    assert_eq!(t_lengths, vec![56, 59, 59, 59, 59, 59, 59, 59]);

    let script_sha256 = sha256::Hash::hash(&pub_lock.script).to_byte_array();
    let out = json!({
        "description": "Honest production-length tags-80 (D = [56, 59*7]) spend on Signet vault #7 (certificate fresh_rust_tags80_signet_7), ground with lygos_qsb::search::pins and assembled with PinsLock::assemble",
        "lock_kind": "tags-80",
        "network": "signet",
        "derivation_index": 7,
        "certificate_label": "fresh_rust_tags80_signet_7",
        "seed": hex::encode(&seed),
        "layout_d": pub_lock.layout.d,
        "cutoff": pub_lock.cutoff(),
        "pubkey": hex::encode(pub_lock.pubkey),
        "coms": pub_lock.coms.iter().map(hex::encode).collect::<Vec<_>>(),
        "script": hex::encode(&pub_lock.script),
        "script_len": pub_lock.script.len(),
        "script_sha256": hex::encode(script_sha256),
        "script_pubkey": hex::encode(&spk),
        "funding_tx": hex::encode(serialize(&funding_tx)),
        "prevout": {
            "txid": funding.outpoint().txid.to_string(),
            "vout": funding.outpoint().vout,
        },
        "amount": funding.amount(),
        "search_seed": hex::encode(search_seed_bytes),
        "nonce_index": found.k,
        "nonce": hex::encode(nonce),
        "tries_done": control.done(),
        "solution": {
            "entries": entries,
            "signs": signs,
            "tags": tag_indices,
            "witness_numbers": w_nums,
        },
        "arrangement_count": exact_count,
        "digests": dig.iter().map(hex::encode).collect::<Vec<_>>(),
        "txid": signed.compute_txid().to_string(),
        "wtxid": signed.compute_wtxid().to_string(),
        "tx": hex::encode(serialize(&signed)),
        "tx_weight": signed.weight().to_wu(),
        "tx_vsize": signed.vsize(),
        "witness_item_count": w_items.len(),
        "witness_payload_max_len": payload_max_len,
        "t_lengths": t_lengths,
        "verifiers": {
            "gate_verify_pins": true,
            "lygos_interp_consensus": lygos_consensus,
            "lygos_interp_standard": lygos_standard,
            "libbitcoinconsensus": core_consensus,
        },
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap());
}

// ================================================================================================
// Pure-SHA-256 N = 91, g = 4 OP_HASH256 locks: tags-79-h256-turbo, tags-85-h256, tags-87-h256
// ================================================================================================

/// Witness indices `(Sigma_i, T_i, A_i, B_i)` in `tags-h256`'s 52-item payload `W[0..51]`.
const H256_POSITIONS: [(usize, usize, usize, usize); tags_h256::H_GATES] = [
    (12, 13, 29, 28), // gate 0
    (11, 14, 30, 27), // gate 1
    (10, 15, 31, 26), // gate 2
    (9, 16, 32, 25),  // gate 3
    (8, 17, 37, 24),  // gate 4 (A4..A8 sit at W[37..=41], above tag3..tag0 at W[33..=36])
    (7, 18, 38, 23),  // gate 5
    (4, 19, 39, 5),   // gate 6
    (2, 20, 40, 3),   // gate 7
    (0, 21, 41, 1),   // gate 8
];

fn h256_idx_at(i: usize) -> usize {
    50 - i
}

fn h256_tag_at(k: usize) -> usize {
    36 - k
}

fn schedule_str(sched: TagSchedule) -> &'static str {
    match sched {
        TagSchedule::W1a => "w1a",
        TagSchedule::W2Opt9 => "w2opt9",
    }
}

fn make_funding_with_tag(spk: &[u8], amount: u64, tag: u8) -> (Transaction, Funding) {
    let funding_tx = Transaction {
        version: Version::TWO,
        lock_time: LockTime::ZERO,
        input: vec![TxIn {
            previous_output: OutPoint {
                txid: Txid::from_byte_array([tag; 32]),
                vout: 0,
            },
            script_sig: ScriptBuf::new(),
            sequence: Sequence::ENABLE_RBF_NO_LOCKTIME,
            witness: Witness::new(),
        }],
        output: vec![TxOut {
            value: Amount::from_sat(amount),
            script_pubkey: ScriptBuf::from_bytes(spk.to_vec()),
        }],
    };
    let funding = Funding::from_tx(&funding_tx, 0).expect("Funding::from_tx");
    (funding_tx, funding)
}

fn pay_output_p2wpkh(fill: u8, amount: u64) -> TxOut {
    let mut spk = vec![0x00, 0x14];
    spk.extend([fill; 20]);
    TxOut {
        value: Amount::from_sat(amount),
        script_pubkey: ScriptBuf::from_bytes(spk),
    }
}

fn h256_keyset_json(
    label: &str,
    source: &str,
    lock_kind: &str,
    p: &TagsH256Public,
    proven_script: Option<&[u8]>,
) -> Value {
    tags_h256::assert_zero_ripemd(&p.script).expect("tags-h256 zero-RIPEMD invariant");
    assert_eq!(
        p.script.len(),
        tags_h256::SCRIPT_BYTES,
        "tags-h256 script length mismatch"
    );
    let pad_payload_len = p.layout.pad_bytes - 1;
    assert_eq!(
        p.script[p.script.len() - p.layout.pad_bytes],
        pad_payload_len as u8,
        "tags-h256 pad push opcode mismatch"
    );
    let pad = &p.script[p.script.len() - pad_payload_len..];
    json!({
        "label": label,
        "source": source,
        "lock_kind": lock_kind,
        "schedule": schedule_str(p.layout.schedule),
        "mu_cap": p.layout.mu_cap,
        "pubkey": hex::encode(p.pubkey),
        "coms": p.coms.iter().map(hex::encode).collect::<Vec<_>>(),
        "pad": hex::encode(pad),
        "pad_seed": hex::encode(p.pad_seed),
        "limits": p.layout.d.iter().map(|&x| u64::from(x)).collect::<Vec<_>>(),
        "script": hex::encode(&p.script),
        "proven_script": proven_script.map(hex::encode),
        "script_len": p.script.len(),
    })
}

fn make_opcode_byte_coms_32(seed_tag: u8) -> Vec<[u8; 32]> {
    (0..tags_h256::N_POOL)
        .map(|i| {
            let mut c = [0u8; 32];
            c[0] = seed_tag;
            c[1] = i as u8;
            // Embed forbidden & structural opcodes inside 32-byte pushdata to prove
            // instruction-boundary parsing ignores pushdata bytes.
            c[2] = 0xa9; // OP_HASH160 (in pushdata only)
            c[3] = 0xa6; // OP_RIPEMD160 (in pushdata only)
            c[4] = 0xa7; // OP_SHA1 (in pushdata only)
            c[5] = 0xaa; // OP_HASH256
            c[6] = 0xa8; // OP_SHA256
            c[7] = 0x5f; // OP_15
            c[8] = 0xaf; // OP_CHECKMULTISIGVERIFY
            c[9] = 0xab; // OP_CODESEPARATOR
            c[10] = 0x7a; // OP_ROLL
            c[11] = 0x6f; // OP_3DUP
            c[12] = 0x82; // OP_SIZE
            c[30] = 0xac; // OP_CHECKSIG
            c[31] = 0xff;
            c
        })
        .collect()
}

fn cmd_emit_keysets_h256() {
    let networks = [
        Network::Mainnet,
        Network::Testnet4,
        Network::Signet,
        Network::Regtest,
    ];

    // ---- tags-79-h256-turbo (W1a) key sets ----
    let mut turbo79_keysets = Vec::new();
    for idx in 0u32..20 {
        let seed: Vec<u8> = (0u8..32)
            .map(|b| {
                b.wrapping_mul(29)
                    .wrapping_add((idx as u8).wrapping_mul(41))
                    .wrapping_add(0x79)
            })
            .collect();
        let s21 = derive::slip21_key(&seed);
        let net = networks[(idx as usize) % networks.len()];
        let VaultLock::TagsH256(lock) =
            VaultLock::derive(&s21, net, LockKind::Tags79H256Turbo, idx).unwrap()
        else {
            panic!("expected TagsH256 lock for Tags79H256Turbo");
        };
        let p = lock.public();
        let prov = proven::tags_h256_script(
            p.layout.schedule,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            p.layout.pad_bytes,
            &p.pad_seed,
        )
        .unwrap();
        assert_eq!(prov, p.script, "proven mismatch on turbo idx={idx}");
        assert_eq!(
            lock.proven_script_pubkey().unwrap().as_slice(),
            p.script_pubkey().as_slice()
        );
        turbo79_keysets.push(h256_keyset_json(
            &format!("dyn_tags79_h256_turbo_prod_{idx}"),
            &format!("VaultLock::derive(seed_{idx}, {net:?}, Tags79H256Turbo, {idx})"),
            "tags-79-h256-turbo",
            p,
            Some(&prov),
        ));
    }
    for fill in [0x71u8, 0x72, 0x73] {
        let lock = TagsH256Lock::from_key(
            &VaultKey([fill; 32]),
            TagsH256Layout::turbo_79_anyonecanpay(),
        )
        .unwrap();
        let p = lock.public();
        let prov = proven::tags_h256_script(
            p.layout.schedule,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            p.layout.pad_bytes,
            &p.pad_seed,
        )
        .unwrap();
        assert_eq!(prov, p.script);
        turbo79_keysets.push(h256_keyset_json(
            &format!("dyn_tags79_h256_turbo_0x81_{fill:02x}"),
            &format!("TagsH256Lock(turbo_79_anyonecanpay, fill=0x{fill:02x})"),
            "tags-79-h256-turbo",
            p,
            Some(&prov),
        ));
    }
    for (idx, tag) in [(0u8, 0x79u8), (1, 0x97)] {
        let coms = make_opcode_byte_coms_32(tag);
        let mut pubkey = [0u8; 33];
        pubkey[0] = if idx == 0 { 0x02 } else { 0x03 };
        for (k, b) in pubkey[1..].iter_mut().enumerate() {
            *b = (k as u8).wrapping_mul(19).wrapping_add(tag);
        }
        let pad_seed = [tag; 32];
        let p = TagsH256Public::for_layout(TagsH256Layout::turbo_79(), coms, pubkey, &pad_seed)
            .unwrap();
        let prov = proven::tags_h256_script(
            p.layout.schedule,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            p.layout.pad_bytes,
            &p.pad_seed,
        )
        .unwrap();
        assert_eq!(prov, p.script);
        turbo79_keysets.push(h256_keyset_json(
            &format!("dyn_tags79_h256_turbo_opcode_bytes_{idx}"),
            "TagsH256Public::for_layout(opcode-byte 32B coms, turbo_79)",
            "tags-79-h256-turbo",
            &p,
            Some(&prov),
        ));
    }

    // ---- tags-85-h256 (W2-Opt9) key sets ----
    let mut h85_keysets = Vec::new();
    for idx in 0u32..20 {
        let seed: Vec<u8> = (0u8..32)
            .map(|b| {
                b.wrapping_mul(37)
                    .wrapping_add((idx as u8).wrapping_mul(47))
                    .wrapping_add(0x85)
            })
            .collect();
        let s21 = derive::slip21_key(&seed);
        let net = networks[(idx as usize) % networks.len()];
        let VaultLock::TagsH256(lock) =
            VaultLock::derive(&s21, net, LockKind::Tags85H256, idx).unwrap()
        else {
            panic!("expected TagsH256 lock for Tags85H256");
        };
        let p = lock.public();
        let prov = proven::tags_h256_script(
            p.layout.schedule,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            p.layout.pad_bytes,
            &p.pad_seed,
        )
        .unwrap();
        assert_eq!(prov, p.script, "proven mismatch on 85-h256 idx={idx}");
        assert_eq!(
            lock.proven_script_pubkey().unwrap().as_slice(),
            p.script_pubkey().as_slice()
        );
        h85_keysets.push(h256_keyset_json(
            &format!("dyn_tags85_h256_prod_{idx}"),
            &format!("VaultLock::derive(seed_{idx}, {net:?}, Tags85H256, {idx})"),
            "tags-85-h256",
            p,
            Some(&prov),
        ));
    }
    for fill in 1u8..=5 {
        let lock =
            TagsH256Lock::from_key(&VaultKey([fill; 32]), test_lengths::tags_85_h256()).unwrap();
        let p = lock.public();
        let prov = proven::tags_h256_script(
            p.layout.schedule,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            p.layout.pad_bytes,
            &p.pad_seed,
        )
        .unwrap();
        assert_eq!(prov, p.script);
        h85_keysets.push(h256_keyset_json(
            &format!("dyn_tags85_h256_test_{fill}"),
            &format!("TagsH256Lock(test_lengths::tags_85_h256(), fill={fill})"),
            "tags-85-h256",
            p,
            Some(&prov),
        ));
    }
    {
        let lock = TagsH256Lock::from_key(
            &VaultKey([0x85; 32]),
            TagsH256Layout::prod_85_anyonecanpay(),
        )
        .unwrap();
        let p = lock.public();
        let prov = proven::tags_h256_script(
            p.layout.schedule,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            p.layout.pad_bytes,
            &p.pad_seed,
        )
        .unwrap();
        assert_eq!(prov, p.script);
        h85_keysets.push(h256_keyset_json(
            "dyn_tags85_h256_0x81",
            "TagsH256Lock(prod_85_anyonecanpay, fill=0x85)",
            "tags-85-h256",
            p,
            Some(&prov),
        ));
    }
    for (idx, tag) in [(0u8, 0x85u8), (1, 0x58)] {
        let coms = make_opcode_byte_coms_32(tag);
        let mut pubkey = [0u8; 33];
        pubkey[0] = if idx == 0 { 0x02 } else { 0x03 };
        for (k, b) in pubkey[1..].iter_mut().enumerate() {
            *b = (k as u8).wrapping_mul(17).wrapping_add(tag);
        }
        let pad_seed = [tag; 32];
        let p =
            TagsH256Public::for_layout(TagsH256Layout::prod_85(), coms, pubkey, &pad_seed).unwrap();
        let prov = proven::tags_h256_script(
            p.layout.schedule,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            p.layout.pad_bytes,
            &p.pad_seed,
        )
        .unwrap();
        assert_eq!(prov, p.script);
        h85_keysets.push(h256_keyset_json(
            &format!("dyn_tags85_h256_opcode_bytes_{idx}"),
            "TagsH256Public::for_layout(opcode-byte 32B coms, prod_85)",
            "tags-85-h256",
            &p,
            Some(&prov),
        ));
    }

    // ---- tags-87-h256 (W1a) key sets ----
    let mut h87_keysets = Vec::new();
    for idx in 0u32..20 {
        let seed: Vec<u8> = (0u8..32)
            .map(|b| {
                b.wrapping_mul(31)
                    .wrapping_add((idx as u8).wrapping_mul(43))
                    .wrapping_add(0x87)
            })
            .collect();
        let s21 = derive::slip21_key(&seed);
        let net = networks[(idx as usize) % networks.len()];
        let VaultLock::TagsH256(lock) =
            VaultLock::derive(&s21, net, LockKind::Tags87H256, idx).unwrap()
        else {
            panic!("expected TagsH256 lock for Tags87H256");
        };
        let p = lock.public();
        let prov = proven::tags_h256_script(
            p.layout.schedule,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            p.layout.pad_bytes,
            &p.pad_seed,
        )
        .unwrap();
        assert_eq!(prov, p.script, "proven mismatch on 87-h256 idx={idx}");
        assert_eq!(
            lock.proven_script_pubkey().unwrap().as_slice(),
            p.script_pubkey().as_slice()
        );
        h87_keysets.push(h256_keyset_json(
            &format!("dyn_tags87_h256_prod_{idx}"),
            &format!("VaultLock::derive(seed_{idx}, {net:?}, Tags87H256, {idx})"),
            "tags-87-h256",
            p,
            Some(&prov),
        ));
    }
    for fill in 1u8..=5 {
        let lock =
            TagsH256Lock::from_key(&VaultKey([fill; 32]), test_lengths::tags_h256()).unwrap();
        let p = lock.public();
        let prov = proven::tags_h256_script(
            p.layout.schedule,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            p.layout.pad_bytes,
            &p.pad_seed,
        )
        .unwrap();
        assert_eq!(prov, p.script);
        h87_keysets.push(h256_keyset_json(
            &format!("dyn_tags87_h256_test_{fill}"),
            &format!("TagsH256Lock(test_lengths::tags_h256(), fill={fill})"),
            "tags-87-h256",
            p,
            Some(&prov),
        ));
    }
    {
        let lock = TagsH256Lock::from_key(
            &VaultKey([0x81; 32]),
            TagsH256Layout::prod_87_anyonecanpay(),
        )
        .unwrap();
        let p = lock.public();
        let prov = proven::tags_h256_script(
            p.layout.schedule,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            p.layout.pad_bytes,
            &p.pad_seed,
        )
        .unwrap();
        assert_eq!(prov, p.script);
        h87_keysets.push(h256_keyset_json(
            "dyn_tags87_h256_0x81",
            "TagsH256Lock(prod_87_anyonecanpay, fill=0x81)",
            "tags-87-h256",
            p,
            Some(&prov),
        ));
    }
    for (idx, tag) in [(0u8, 0x87u8), (1, 0x78)] {
        let coms = make_opcode_byte_coms_32(tag);
        let mut pubkey = [0u8; 33];
        pubkey[0] = if idx == 0 { 0x03 } else { 0x02 };
        for (k, b) in pubkey[1..].iter_mut().enumerate() {
            *b = (k as u8).wrapping_mul(23).wrapping_add(tag);
        }
        let pad_seed = [tag; 32];
        let p =
            TagsH256Public::for_layout(TagsH256Layout::prod_87(), coms, pubkey, &pad_seed).unwrap();
        let prov = proven::tags_h256_script(
            p.layout.schedule,
            &p.coms,
            &p.pubkey,
            &p.layout.d,
            p.layout.pad_bytes,
            &p.pad_seed,
        )
        .unwrap();
        assert_eq!(prov, p.script);
        h87_keysets.push(h256_keyset_json(
            &format!("dyn_tags87_h256_opcode_bytes_{idx}"),
            "TagsH256Public::for_layout(opcode-byte 32B coms, prod_87)",
            "tags-87-h256",
            &p,
            Some(&prov),
        ));
    }

    let out = json!({
        "tags_79_h256_turbo": turbo79_keysets,
        "tags_85_h256": h85_keysets,
        "tags_87_h256": h87_keysets,
    });
    println!("{}", serde_json::to_string(&out).unwrap());
}

fn cmd_grind_h256_prod(kind: LockKind, threads: usize, search_seed_byte: u8) {
    let (mult, add, expected_d, kind_str, desc_d) = match kind {
        LockKind::Tags79H256Turbo => (
            67u8,
            0x79u8,
            tags_h256::LIMITS_79_TURBO,
            "tags-79-h256-turbo",
            "W1a, D = [58, 59*5, 58, 59, 59], mu_cap = 1",
        ),
        LockKind::Tags85H256 => (
            69u8,
            0x85u8,
            tags_h256::LIMITS_85,
            "tags-85-h256",
            "W2-Opt9, D = [58, 59*5, 58, 59, 58], mu_cap = 4",
        ),
        LockKind::Tags87H256 => (
            71u8,
            0x87u8,
            tags_h256::LIMITS_87,
            "tags-87-h256",
            "W1a, D = [58, 59*5, 58, 59, 58], mu_cap = 1",
        ),
        _ => panic!("expected Tags79H256Turbo, Tags85H256, or Tags87H256"),
    };

    let seed: Vec<u8> = (0u8..64)
        .map(|i| i.wrapping_mul(mult).wrapping_add(add))
        .collect();
    let s21 = derive::slip21_key(&seed);
    let VaultLock::TagsH256(lock) =
        VaultLock::derive(&s21, Network::Signet, kind, 7).expect("derive tags-h256")
    else {
        panic!("expected TagsH256 lock");
    };
    let p = lock.public();
    assert_eq!(p.layout.d, expected_d);
    assert_eq!(p.script.len(), tags_h256::SCRIPT_BYTES);
    tags_h256::assert_zero_ripemd(&p.script).expect("zero-RIPEMD");
    assert_eq!(
        lock.proven_script_pubkey().unwrap().as_slice(),
        p.script_pubkey().as_slice()
    );

    let spk = p.script_pubkey();
    let (funding_tx, funding) = make_funding_with_tag(&spk, 100_000, add);
    let tpl = SpendTemplate::for_kind(kind, &funding, vec![pay_output_p2wpkh(0x33, 90_000)])
        .expect("SpendTemplate::for_kind")
        .with_mode(SpendMode::TwoLevel)
        .expect("TwoLevel");
    let base_tx = tpl.tx_with(&[0u8; 32], 0);
    let search_seed = [search_seed_byte; 32];
    let control = Control::new();
    eprintln!(
        "Grinding real production-length {kind_str} ({desc_d}) spend on Signet vault #7 (seed_byte=0x{search_seed_byte:02x}) with {threads} threads..."
    );
    let t0 = std::time::Instant::now();
    let found = tags_h256::grind(
        &lock,
        &base_tx,
        0,
        funding.amount(),
        &search_seed,
        GrindSlot::Mode5LockTime,
        &control,
        threads,
    )
    .expect("tags_h256::grind");
    let elapsed = t0.elapsed().as_secs_f64();
    eprintln!(
        "Found {kind_str} solution at k={} (tries={}) in {:.2}s",
        found.k,
        control.done(),
        elapsed
    );

    let signed = lock
        .assemble_as(&found.tx, &funding, &found.sol, SpendMode::TwoLevel)
        .expect("lock.assemble_as");
    let nonce = gate::verify_tags_h256_as(p, &funding, &signed, SpendMode::TwoLevel)
        .expect("gate::verify_tags_h256_as");

    let lygos_consensus = eval_lygos(&signed, &spk, funding.amount(), 0);
    let lygos_standard = verify_input(&signed, 0, &spk, funding.amount(), Flags::STANDARD).is_ok();
    let core_consensus = eval_core(&signed, &spk, funding.amount(), 0);
    assert!(lygos_consensus && lygos_standard && core_consensus);

    let w_items = items(&signed);
    assert_eq!(w_items.len(), 53);
    let payload_max_len = w_items[..52].iter().map(Vec::len).max().unwrap_or(0);
    assert!(payload_max_len <= 80);
    let t_lengths: Vec<usize> = H256_POSITIONS
        .iter()
        .map(|&(_, ti, _, _)| w_items[ti].len())
        .collect();
    assert_eq!(
        t_lengths,
        expected_d
            .iter()
            .map(|&d| usize::from(d))
            .collect::<Vec<_>>()
    );
    let arr_count = tags_h256::arrangements_cap(
        p.layout.schedule,
        &found.sol.entries,
        &found.sol.tags,
        p.layout.mu_cap,
    );
    assert!(arr_count >= 1 && arr_count <= p.layout.mu_cap);

    let pad = &p.script[p.script.len() - 17..];
    let script_sha256 = sha256::Hash::hash(&p.script).to_byte_array();
    let out = json!({
        "description": format!("Honest production-length {kind_str} ({desc_d}, N = 91, g = 4, OP_HASH256 + OP_SHA256, zero RIPEMD-160 / zero SHA-1) spend on Signet vault #7, ground with lygos_qsb::tags_h256::grind and assembled with TagsH256Lock::assemble_as(TwoLevel)"),
        "lock_kind": kind_str,
        "schedule": schedule_str(p.layout.schedule),
        "mu_cap": p.layout.mu_cap,
        "network": "signet",
        "derivation_index": 7,
        "seed": hex::encode(&seed),
        "layout_d": p.layout.d,
        "pubkey": hex::encode(p.pubkey),
        "coms": p.coms.iter().map(hex::encode).collect::<Vec<_>>(),
        "pad": hex::encode(pad),
        "pad_seed": hex::encode(p.pad_seed),
        "script": hex::encode(&p.script),
        "script_len": p.script.len(),
        "script_sha256": hex::encode(script_sha256),
        "script_pubkey": hex::encode(&spk),
        "funding_tx": hex::encode(serialize(&funding_tx)),
        "prevout": {
            "txid": funding.outpoint().txid.to_string(),
            "vout": funding.outpoint().vout,
        },
        "amount": funding.amount(),
        "search_seed": hex::encode(search_seed),
        "nonce_index": found.k,
        "epoch_salt": hex::encode(nonce),
        "lock_time": signed.lock_time.to_consensus_u32(),
        "tries_done": control.done(),
        "elapsed_sec": (elapsed * 100.0).round() / 100.0,
        "solution": {
            "entries": found.sol.entries,
            "signs": found.sol.signs,
            "tags": found.sol.tags,
            "witness_numbers": found.sol.w_nums,
        },
        "arrangement_count": arr_count,
        "txid": signed.compute_txid().to_string(),
        "wtxid": signed.compute_wtxid().to_string(),
        "tx": hex::encode(serialize(&signed)),
        "tx_weight": signed.weight().to_wu(),
        "tx_vsize": signed.vsize(),
        "witness_item_count": w_items.len(),
        "witness_payload_max_len": payload_max_len,
        "t_lengths": t_lengths,
        "verifiers": {
            "gate_verify_tags_h256": true,
            "lygos_interp_consensus": lygos_consensus,
            "lygos_interp_standard": lygos_standard,
            "libbitcoinconsensus": core_consensus,
        },
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap());
}

fn grind_h256_spend(
    kind: LockKind,
    layout: TagsH256Layout,
    fill: u8,
    search_seed: [u8; 32],
    threads: usize,
) -> (TagsH256Lock, Funding, Transaction, TagsH256Solution) {
    let lock = TagsH256Lock::from_key(&VaultKey([fill; 32]), layout).unwrap();
    let spk = lock.public().script_pubkey();
    let (_, funding) = make_funding_with_tag(&spk, 100_000, fill);
    let tpl = SpendTemplate::for_kind(kind, &funding, vec![pay_output_p2wpkh(0x22, 90_000)])
        .unwrap()
        .with_mode(SpendMode::TwoLevel)
        .unwrap();
    let base_tx = tpl.tx_with(&[0u8; 32], 0);
    let control = Control::new();
    let found = tags_h256::grind(
        &lock,
        &base_tx,
        0,
        funding.amount(),
        &search_seed,
        GrindSlot::Mode5LockTime,
        &control,
        threads,
    )
    .expect("tags-h256 grind");
    let signed = lock
        .assemble_as(&found.tx, &funding, &found.sol, SpendMode::TwoLevel)
        .expect("assemble tags-h256");
    assert!(
        gate::verify_tags_h256_as(lock.public(), &funding, &signed, SpendMode::TwoLevel).is_ok()
    );
    (lock, funding, signed, found.sol)
}

fn emit_h256_prod_fixture_cases(
    out: &mut impl Write,
    path: &str,
    valid_cat: &str,
    adv_cat: &str,
    label: &str,
    expected_t: [usize; 3],
) {
    let [expected_t0, expected_t6, expected_t8] = expected_t;
    let raw = fs::read_to_string(path).unwrap_or_else(|e| panic!("read {path}: {e}"));
    let v: Value = serde_json::from_str(&raw).unwrap_or_else(|e| panic!("parse {path}: {e}"));
    let spk = hex::decode(v["script_pubkey"].as_str().unwrap()).unwrap();
    let amount = v["amount"].as_u64().unwrap();
    let tx: Transaction = deserialize(&hex::decode(v["tx"].as_str().unwrap()).unwrap()).unwrap();
    emit_case(out, valid_cat, label, true, &spk, amount, &tx, 0);

    let w = items(&tx);
    assert_eq!(w.len(), 53);
    assert_eq!(
        w[H256_POSITIONS[0].1].len(),
        expected_t0,
        "{label}: T_0 length mismatch"
    );
    assert_eq!(
        w[H256_POSITIONS[6].1].len(),
        expected_t6,
        "{label}: T_6 length mismatch"
    );
    assert_eq!(
        w[H256_POSITIONS[8].1].len(),
        expected_t8,
        "{label}: T_8 length mismatch"
    );

    // Flip bit & pad over limit on T_0, T_6, and T_8
    for (g, glen) in [(0usize, expected_t0), (6, expected_t6), (8, expected_t8)] {
        let ti = H256_POSITIONS[g].1;
        let mut m = w.clone();
        m[ti][glen / 2] ^= 0x01;
        emit_case(
            out,
            adv_cat,
            &format!("prod_flip_T{g}"),
            false,
            &spk,
            amount,
            &with_witness(&tx, &m),
            0,
        );
        let mut m2 = w.clone();
        m2[ti].push(0x01);
        emit_case(
            out,
            adv_cat,
            &format!("prod_pad_T{g}_over_limit"),
            false,
            &spk,
            amount,
            &with_witness(&tx, &m2),
            0,
        );
    }
    // Wrong 32-byte opening preimage (OP_HASH256 mismatch) & 20-byte OP_HASH160 opening substitution
    for g in [0usize, 6] {
        let si = H256_POSITIONS[g].0;
        let mut m = w.clone();
        m[si] = sha256::Hash::hash(&w[si]).to_byte_array().to_vec();
        emit_case(
            out,
            adv_cat,
            &format!("prod_wrong_32b_opening_sigma{g}"),
            false,
            &spk,
            amount,
            &with_witness(&tx, &m),
            0,
        );
        let mut m20 = w.clone();
        m20[si] = hash160::Hash::hash(&w[si]).to_byte_array().to_vec();
        emit_case(
            out,
            adv_cat,
            &format!("prod_hash160_20b_opening_sigma{g}"),
            false,
            &spk,
            amount,
            &with_witness(&tx, &m20),
            0,
        );
    }
    // Wrong 32-byte tag preimage (OP_SHA256 mismatch), 20-byte OP_HASH160 tag substitution, and tag swap
    {
        let mut m = w.clone();
        m[h256_tag_at(0)][0] ^= 0x01;
        emit_case(
            out,
            adv_cat,
            "prod_wrong_32b_tag0",
            false,
            &spk,
            amount,
            &with_witness(&tx, &m),
            0,
        );
        let mut m20 = w.clone();
        m20[h256_tag_at(0)] = hash160::Hash::hash(&w[h256_tag_at(0)])
            .to_byte_array()
            .to_vec();
        emit_case(
            out,
            adv_cat,
            "prod_hash160_20b_tag0",
            false,
            &spk,
            amount,
            &with_witness(&tx, &m20),
            0,
        );
        let mut mswap = w.clone();
        mswap.swap(33, 34);
        emit_case(
            out,
            adv_cat,
            "prod_swap_tags",
            false,
            &spk,
            amount,
            &with_witness(&tx, &mswap),
            0,
        );
    }
    // Perturb Idx(0) and Idx(6)
    for pos in [0usize, 6] {
        let mut m = w.clone();
        let at = h256_idx_at(pos);
        let honest = decode_num(&m[at]);
        m[at] = encode_num(if honest > 0 { honest - 1 } else { honest + 1 });
        emit_case(
            out,
            adv_cat,
            &format!("prod_perturb_idx{pos}"),
            false,
            &spk,
            amount,
            &with_witness(&tx, &m),
            0,
        );
    }
    // Flip nLockTime and OP_RETURN epoch salt
    {
        let mut moved = tx.clone();
        moved.lock_time = LockTime::from_consensus(moved.lock_time.to_consensus_u32() ^ 1);
        emit_case(
            out,
            adv_cat,
            "prod_locktime_flip",
            false,
            &spk,
            amount,
            &moved,
            0,
        );
    }
    {
        let mut moved = tx.clone();
        let last_out = moved.output.last_mut().unwrap();
        let mut sb = last_out.script_pubkey.to_bytes();
        let last_i = sb.len() - 1;
        sb[last_i] ^= 0x01;
        last_out.script_pubkey = ScriptBuf::from_bytes(sb);
        emit_case(
            out,
            adv_cat,
            "prod_salt_flip",
            false,
            &spk,
            amount,
            &moved,
            0,
        );
    }
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn emit_h256_lock_mutations(
    out: &mut impl Write,
    prefix: &str,
    primary: &(TagsH256Lock, Funding, Transaction, TagsH256Solution),
    past_pool_spend: &(TagsH256Lock, Funding, Transaction, TagsH256Solution),
    rand_spend: &(TagsH256Lock, Funding, Transaction, TagsH256Solution),
    rand_seed: u64,
    full_open_past_pool: bool,
) {
    let cat = |suffix: &str| format!("{prefix}_{suffix}");

    // 1. Valid non-minimal CScriptNum witness numbers + non-minimal M15
    {
        let (lock, f, tx, _) = primary;
        let spk = lock.public().script_pubkey();
        let w = items(tx);
        for (pos, pad_bytes) in [(0usize, 1usize), (4, 2), (8, 1)] {
            let at = h256_idx_at(pos);
            let mut enc = w[at].clone();
            if enc.len() + pad_bytes <= 4 {
                enc.extend(std::iter::repeat_n(0x00, pad_bytes));
                let mut m = w.clone();
                m[at] = enc;
                emit_case(
                    out,
                    &cat("valid_nonminimal_consensus"),
                    &format!("nonminimal_idx{pos}_pad{pad_bytes}"),
                    true,
                    &spk,
                    f.amount(),
                    &with_witness(tx, &m),
                    0,
                );
            }
        }
        let mut m = w.clone();
        m[22] = vec![0x0f, 0x00]; // non-minimal 15
        emit_case(
            out,
            &cat("valid_nonminimal_consensus"),
            "nonminimal_m15",
            true,
            &spk,
            f.amount(),
            &with_witness(tx, &m),
            0,
        );
    }

    // 2. Adversarial: DER length > limit + [64..=73] dead-zone probes
    {
        let (lock, f, tx, _) = primary;
        let p = lock.public();
        let spk = p.script_pubkey();
        let w_orig = items(tx);

        for g in [0usize, 6] {
            let ti = H256_POSITIONS[g].1;
            let mut m = w_orig.clone();
            let orig_len = m[ti].len();
            m[ti].push(0x01);
            emit_case(
                out,
                &cat("adv_der_length_limit"),
                &format!("pad_T{g}_{orig_len}_to_{}", orig_len + 1),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }

        // Cross-layout tightened script checks (preserving schedule)
        let target_layouts: Vec<(&str, usize, TagsH256Layout)> = match p.layout.schedule {
            TagSchedule::W1a => vec![
                ("turbo79_d58_g6", 6usize, TagsH256Layout::turbo_79()),
                ("prod87_d58_g8", 8usize, TagsH256Layout::prod_87()),
            ],
            TagSchedule::W2Opt9 => vec![
                ("prod85_d58_g6", 6usize, TagsH256Layout::prod_85()),
                ("prod85_d58_g8", 8usize, TagsH256Layout::prod_85()),
            ],
        };
        for (target_name, gate_idx, target_layout) in target_layouts {
            if p.layout.d[gate_idx] <= target_layout.d[gate_idx] {
                continue;
            }
            let tight_script =
                tags_h256::build_script(&target_layout, &p.pubkey, &p.coms, &p.pad_seed).unwrap();
            let spk_tight = p2wsh_script_pubkey(&tight_script);
            let mut w = w_orig.clone();
            *w.last_mut().unwrap() = tight_script;
            emit_case(
                out,
                &cat("adv_der_length_limit"),
                &format!("{target_name}_with_{}B_T{gate_idx}", p.layout.d[gate_idx]),
                false,
                &spk_tight,
                f.amount(),
                &with_witness(tx, &w),
                0,
            );
            let mut m_trunc = w.clone();
            m_trunc[H256_POSITIONS[gate_idx].1].truncate(usize::from(target_layout.d[gate_idx]));
            emit_case(
                out,
                &cat("adv_der_length_limit"),
                &format!("{target_name}_truncated_T{gate_idx}"),
                false,
                &spk_tight,
                f.amount(),
                &with_witness(tx, &m_trunc),
                0,
            );
        }

        // Pad T_0, T_6, T_8 across every length in the [64..=73] DER dead zone
        for g in [0usize, 6, 8] {
            let ti = H256_POSITIONS[g].1;
            for dz_len in 64usize..=73 {
                let mut m = w_orig.clone();
                m[ti].resize(dz_len, 0x01);
                emit_case(
                    out,
                    &cat("adv_der_length_limit"),
                    &format!("deadzone_gate{g}_len{dz_len}"),
                    false,
                    &spk,
                    f.amount(),
                    &with_witness(tx, &m),
                    0,
                );
            }
        }
    }

    // 3. Adversarial: single-bit flip in EVERY ONE of the 52 payload witness items (W[0..51])
    {
        let (lock, f, tx, _) = primary;
        let spk = lock.public().script_pubkey();
        let w = items(tx);
        for (i, item) in w.iter().enumerate().take(w.len() - 1) {
            let mut m = w.clone();
            if item.is_empty() {
                m[i] = vec![0x01];
            } else {
                m[i][item.len() / 2] ^= 0x01;
            }
            emit_case(
                out,
                &cat("adv_single_bit_witness"),
                &format!("flip_item_{i}"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
    }

    // 4. Adversarial: all 6 pairwise tag swaps (W[33..36]) + forged tag from Sigma_k
    {
        let (lock, f, tx, _) = primary;
        let spk = lock.public().script_pubkey();
        let w = items(tx);
        for a in 0..tags_h256::G_TAGS {
            for b in (a + 1)..tags_h256::G_TAGS {
                let mut m = w.clone();
                m.swap(h256_tag_at(a), h256_tag_at(b));
                emit_case(
                    out,
                    &cat("adv_tag_swaps"),
                    &format!("swap_tag_{a}_{b}"),
                    false,
                    &spk,
                    f.amount(),
                    &with_witness(tx, &m),
                    0,
                );
            }
        }
        for (k, &(si, _, _, _)) in H256_POSITIONS.iter().take(tags_h256::G_TAGS).enumerate() {
            let mut m = w.clone();
            m[h256_tag_at(k)] = sha256::Hash::hash(&w[si]).to_byte_array().to_vec();
            emit_case(
                out,
                &cat("adv_tag_swaps"),
                &format!("tag{k}_from_sigma"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
    }

    // 5. Adversarial: OP_HASH256 opening preimage, OP_SHA256 tag preimage, and 20-byte OP_HASH160 substitutions
    {
        let (lock, f, tx, _) = primary;
        let spk = lock.public().script_pubkey();
        let w = items(tx);
        for (g, &(si, _, _, _)) in H256_POSITIONS.iter().enumerate() {
            let sigma = &w[si];
            let next_sigma = &w[H256_POSITIONS[(g + 1) % tags_h256::H_GATES].0];
            let subs: [(&str, Vec<u8>); 6] = [
                (
                    "opening_single_sha256_32b",
                    sha256::Hash::hash(sigma).to_byte_array().to_vec(),
                ),
                (
                    "opening_hash256_digest_32b",
                    sha256d::Hash::hash(sigma).to_byte_array().to_vec(),
                ),
                ("opening_swapped_sigma", next_sigma.clone()),
                (
                    "opening_hash160_20b",
                    hash160::Hash::hash(sigma).to_byte_array().to_vec(),
                ),
                (
                    "opening_ripemd160_20b",
                    ripemd160::Hash::hash(sigma).to_byte_array().to_vec(),
                ),
                ("opening_trunc_20b", sigma[..20].to_vec()),
            ];
            for (lbl, rep) in subs {
                let mut m = w.clone();
                m[si] = rep;
                emit_case(
                    out,
                    &cat("adv_hash256_preimage"),
                    &format!("gate{g}_{lbl}"),
                    false,
                    &spk,
                    f.amount(),
                    &with_witness(tx, &m),
                    0,
                );
            }
        }
        for k in 0..tags_h256::G_TAGS {
            let ti = h256_tag_at(k);
            let tag_val = &w[ti];
            assert_eq!(tag_val.len(), 32, "tags-h256 tag must be 32 bytes");
            let mut flipped_first = tag_val.clone();
            flipped_first[0] ^= 0x80;
            let mut flipped_last = tag_val.clone();
            flipped_last[31] ^= 0x01;
            let subs: [(&str, Vec<u8>); 6] = [
                ("tag_flip_b0_32b", flipped_first),
                ("tag_flip_b31_32b", flipped_last),
                (
                    "tag_sha256_digest_32b",
                    sha256::Hash::hash(tag_val).to_byte_array().to_vec(),
                ),
                (
                    "tag_hash160_20b",
                    hash160::Hash::hash(tag_val).to_byte_array().to_vec(),
                ),
                (
                    "tag_ripemd160_20b",
                    ripemd160::Hash::hash(tag_val).to_byte_array().to_vec(),
                ),
                ("tag_trunc_20b", tag_val[..20].to_vec()),
            ];
            for (lbl, rep) in subs {
                let mut m = w.clone();
                m[ti] = rep;
                emit_case(
                    out,
                    &cat("adv_hash256_preimage"),
                    &format!("tag{k}_{lbl}"),
                    false,
                    &spk,
                    f.amount(),
                    &with_witness(tx, &m),
                    0,
                );
            }
        }
    }

    // 6. Adversarial: full witness-number sweep across Idx(0..8) (-1..=145, excluding honest)
    {
        let (lock, f, tx, _) = primary;
        let spk = lock.public().script_pubkey();
        let w = items(tx);
        for i in 0..tags_h256::H_GATES {
            let at = h256_idx_at(i);
            let honest = decode_num(&w[at]);
            for val in -1..=145i64 {
                if val == honest {
                    continue;
                }
                let mut m = w.clone();
                m[at] = encode_num(val);
                emit_case(
                    out,
                    &cat("adv_number_sweep"),
                    &format!("pos{i}_val{val}"),
                    false,
                    &spk,
                    f.amount(),
                    &with_witness(tx, &m),
                    0,
                );
            }
        }
    }

    // 7. Adversarial: m = 5 tag-margin pool-boundary & opening roll-past-pool attacks (N = 91)
    {
        let (lock, f, tx, sol) = past_pool_spend;
        let spk = lock.public().script_pubkey();
        let p = lock.public();
        let w = items(tx);

        // 7a. Opening rolls past the 91-item pool with matching 32-byte OP_HASH256 commitment planted
        let open_depths: &[i64] = if full_open_past_pool {
            &[91, 94, 100, 115, 130, 140]
        } else {
            &[91, 95, 110, 140]
        };
        let plant_slots: &[usize] = if full_open_past_pool {
            &[0, 6, 13, 23, 29, 33, 37, 38, 39, 40, 41]
        } else {
            &[0, 13, 33, 37, 39, 41]
        };
        for (i, &entry) in sol.entries.iter().enumerate() {
            let want = p.coms[entry].to_vec();
            for &d in open_depths {
                for &slot in plant_slots {
                    let mut m = w.clone();
                    m[h256_idx_at(i)] = encode_num(d);
                    m[slot].clone_from(&want);
                    emit_case(
                        out,
                        &cat("adv_m5_past_pool"),
                        &format!("open_pos{i}_d{d}_slot{slot}"),
                        false,
                        &spk,
                        f.amount(),
                        &with_witness(tx, &m),
                        0,
                    );
                }
            }
        }

        // 7b. Tag rolls past the pool boundary into the m = 5 buffer (W[37..=41]) planting exact 32B OP_SHA256 target
        let tag_hashes: Vec<Vec<u8>> = (0..tags_h256::G_TAGS)
            .map(|k| {
                sha256::Hash::hash(&w[h256_tag_at(k)])
                    .to_byte_array()
                    .to_vec()
            })
            .collect();
        let w1_val = decode_num(&w[h256_idx_at(1)]);
        let w4_val = decode_num(&w[h256_idx_at(4)]);
        let w6_val = decode_num(&w[h256_idx_at(6)]);
        let tag_probes: Vec<(&str, usize, i64, usize)> = match p.layout.schedule {
            TagSchedule::W1a => vec![
                ("w1a_tag0_90", 0, w1_val + 90, 0),
                ("w1a_tag0_96", 0, w1_val + 96, 0),
                ("w1a_tag1_87", 3, w4_val + 87, 1),
                ("w1a_tag1_94", 3, w4_val + 94, 1),
                ("w1a_tag2_84", 5, 84, 2),
                ("w1a_tag2_91", 5, 91, 2),
                ("w1a_tag3_82", 7, 82, 3),
                ("w1a_tag3_90", 7, 90, 3),
            ],
            TagSchedule::W2Opt9 => vec![
                ("w2_tag0_90", 0, 90, 0),
                ("w2_tag0_96", 0, 96, 0),
                ("w2_tag1_87", 1, w1_val + 87, 1),
                ("w2_tag1_94", 1, w1_val + 94, 1),
                ("w2_tag2_84", 4, w4_val + 84, 2),
                ("w2_tag2_91", 4, w4_val + 91, 2),
                ("w2_tag3_82", 6, w6_val + 82, 3),
                ("w2_tag3_90", 6, w6_val + 90, 3),
            ],
        };
        for (atk, idx_pos, new_val, tag_k) in tag_probes {
            for &slot in &[29usize, 32, 33, 36, 37, 38, 39, 40, 41] {
                let mut m = w.clone();
                m[h256_idx_at(idx_pos)] = encode_num(new_val);
                m[slot].clone_from(&tag_hashes[tag_k]);
                emit_case(
                    out,
                    &cat("adv_m5_past_pool"),
                    &format!("{atk}_slot{slot}"),
                    false,
                    &spk,
                    f.amount(),
                    &with_witness(tx, &m),
                    0,
                );
            }
        }

        // 7c. Cumulative worst-case: all 4 tag rolls miss the pool simultaneously while planting in W[37..=40]
        for shift in [0i64, 2, 5, 10, 16] {
            let mut m = w.clone();
            m[h256_idx_at(0)] = encode_num(w1_val + 88 + shift);
            m[h256_idx_at(3)] = encode_num(w4_val + 85 + shift);
            m[h256_idx_at(5)] = encode_num(82 + shift);
            m[h256_idx_at(7)] = encode_num(80 + shift);
            for (k, th) in tag_hashes.iter().enumerate() {
                m[37 + k].clone_from(th);
            }
            emit_case(
                out,
                &cat("adv_m5_past_pool"),
                &format!("all4_tags_past_pool_shift_{shift}"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
    }

    // 8. Adversarial: Hub D_9 OP_15 OP_CHECKMULTISIGVERIFY attacks
    {
        let (lock, f, tx, _) = primary;
        let spk = lock.public().script_pubkey();
        let w = items(tx);
        for (lbl, dum) in [("dummy_01", vec![0x01]), ("dummy_00", vec![0x00])] {
            let mut m = w.clone();
            m[6] = dum;
            emit_case(
                out,
                &cat("adv_multisig_op15"),
                lbl,
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        for bad_m in [-1i64, 0, 1, 14, 16, 20, 21] {
            let mut m = w.clone();
            m[22] = encode_num(bad_m);
            emit_case(
                out,
                &cat("adv_multisig_op15"),
                &format!("wrong_m15_{bad_m}"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        let ms_keys: [usize; 15] = [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 37, 38, 39, 40, 41];
        for (k, pair) in ms_keys.windows(2).enumerate() {
            let mut m = w.clone();
            m.swap(pair[0], pair[1]);
            emit_case(
                out,
                &cat("adv_multisig_op15"),
                &format!("swap_key_adj_{k}"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        for (a, b) in [(0usize, 14usize), (2, 10), (5, 6), (9, 10)] {
            let mut m = w.clone();
            m.swap(ms_keys[a], ms_keys[b]);
            emit_case(
                out,
                &cat("adv_multisig_op15"),
                &format!("swap_key_far_{a}_{b}"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        for (k, &key_idx) in ms_keys.iter().enumerate() {
            let mut m = w.clone();
            m[key_idx] = w[ms_keys[(k + 1) % 15]].clone();
            emit_case(
                out,
                &cat("adv_multisig_op15"),
                &format!("dup_key_{k}"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        for k in 0..14 {
            let mut m = w.clone();
            m.swap(7 + k, 8 + k);
            emit_case(
                out,
                &cat("adv_multisig_op15"),
                &format!("swap_sig_adj_{k}"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        for k in 0..15 {
            let mut m = w.clone();
            m[7 + k] = vec![];
            emit_case(
                out,
                &cat("adv_multisig_op15"),
                &format!("empty_sig_{k}_nullfail"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
            let mut m2 = w.clone();
            m2[7 + k] = w[7 + ((k + 1) % 15)].clone();
            emit_case(
                out,
                &cat("adv_multisig_op15"),
                &format!("dup_sig_{k}"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m2),
                0,
            );
        }
        {
            let mut m = w.clone();
            m.remove(13);
            emit_case(
                out,
                &cat("adv_multisig_op15"),
                "dropped_sig_T0",
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        {
            let mut m = w.clone();
            m[ms_keys[10]][0] = 0x05;
            emit_case(
                out,
                &cat("adv_multisig_op15"),
                "invalid_pubkey_prefix_A4",
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
    }

    // 9. Adversarial: CScriptNum / OP_SUB / OP_ABS edge cases
    {
        let (lock, f, tx, _) = primary;
        let spk = lock.public().script_pubkey();
        let w = items(tx);
        let edge_nums: &[(&str, Vec<u8>)] = &[
            ("5byte_overflow", vec![0x01, 0x00, 0x00, 0x00, 0x00]),
            ("neg_zero", vec![0x80]),
            ("neg_zero_4b", vec![0x00, 0x00, 0x00, 0x80]),
            ("neg_one", vec![0x81]),
            ("min_i31", vec![0xff, 0xff, 0xff, 0xff]),
            ("max_i31", vec![0xff, 0xff, 0xff, 0x7f]),
        ];
        for (label, bytes) in edge_nums {
            for pos in [0usize, 2, 3, 5, 7, 8] {
                let mut m = w.clone();
                m[h256_idx_at(pos)] = bytes.clone();
                emit_case(
                    out,
                    &cat("adv_script_num_edge"),
                    &format!("pos{pos}_{label}"),
                    false,
                    &spk,
                    f.amount(),
                    &with_witness(tx, &m),
                    0,
                );
            }
        }
        for (lbl, p1, p2) in [("p2", 0usize, 1usize), ("f21a", 3, 4), ("j4_or_p2", 5, 6)] {
            let mut m = w.clone();
            m[h256_idx_at(p1)] = vec![0xff, 0xff, 0xff, 0x7f];
            m[h256_idx_at(p2)] = vec![0xff, 0xff, 0xff, 0xff];
            emit_case(
                out,
                &cat("adv_script_num_edge"),
                &format!("{lbl}_sub_overflow_abs"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
    }

    // 10. Adversarial: witness shape / CLEANSTACK / BIP 66 / amount / script hash mismatch
    {
        let (lock, f, tx, _) = primary;
        let spk = lock.public().script_pubkey();
        let w = items(tx);
        emit_case(
            out,
            &cat("adv_witness_shape"),
            "empty_witness",
            false,
            &spk,
            f.amount(),
            &with_witness(tx, &[]),
            0,
        );
        {
            let mut m = w.clone();
            m.remove(51);
            emit_case(
                out,
                &cat("adv_witness_shape"),
                "missing_owner_sig",
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        {
            let mut m = w.clone();
            m.insert(0, vec![0x01]);
            emit_case(
                out,
                &cat("adv_witness_shape"),
                "extra_bottom_item_cleanstack",
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        {
            let mut m = w.clone();
            let last = m.len() - 1;
            m.insert(last, vec![0x01]);
            emit_case(
                out,
                &cat("adv_witness_shape"),
                "extra_top_item",
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        {
            let mut m = w.clone();
            m[51].push(0x01);
            emit_case(
                out,
                &cat("adv_witness_shape"),
                "nonstrict_der_owner_sig",
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        {
            let mut m = w.clone();
            m[51] = vec![];
            emit_case(
                out,
                &cat("adv_witness_shape"),
                "empty_owner_sig",
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        {
            let mut m = w.clone();
            let last_i = m.len() - 1;
            m[last_i][0] ^= 0x01;
            emit_case(
                out,
                &cat("adv_witness_shape"),
                "mutated_witness_script_hash_mismatch",
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
        emit_case(
            out,
            &cat("adv_witness_shape"),
            "wrong_funding_amount",
            false,
            &spk,
            f.amount() + 1,
            tx,
            0,
        );
    }

    // 11. Adversarial: 300 deterministic PRNG random mutations near honest witness
    {
        let (lock, f, tx, _) = rand_spend;
        let spk = lock.public().script_pubkey();
        let coms = &lock.public().coms;
        let w = items(tx);
        let mut rng = Rng(rand_seed);
        for run in 0..300usize {
            let mut m = w.clone();
            for _ in 0..=rng.below(3) {
                let slot = rng.below(w.len() - 1);
                match rng.below(6) {
                    0 => {
                        m[h256_idx_at(rng.below(tags_h256::H_GATES))] =
                            encode_num(rng.below(145) as i64)
                    }
                    1 => {
                        let other = rng.below(w.len() - 1);
                        m.swap(slot, other);
                    }
                    2 => m[slot] = coms[rng.below(tags_h256::N_POOL)].to_vec(),
                    3 => {
                        let c = rng.below(tags_h256::H_GATES);
                        m[slot] = sha256::Hash::hash(&w[H256_POSITIONS[c].0])
                            .to_byte_array()
                            .to_vec();
                    }
                    4 => {
                        let c = rng.below(tags_h256::H_GATES);
                        m[h256_tag_at(rng.below(tags_h256::G_TAGS))] =
                            sha256::Hash::hash(&w[H256_POSITIONS[c].0])
                                .to_byte_array()
                                .to_vec();
                    }
                    _ => m[slot] = hash160::Hash::hash(&w[slot]).to_byte_array().to_vec(),
                }
            }
            if m == w {
                continue;
            }
            emit_case(
                out,
                &cat("adv_random_mutations"),
                &format!("rand_{run}"),
                false,
                &spk,
                f.amount(),
                &with_witness(tx, &m),
                0,
            );
        }
    }
}

fn cmd_emit_spends_h256(
    d79_spend_path: Option<&str>,
    d85_spend_path: Option<&str>,
    d87_spend_path: Option<&str>,
) {
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());

    // 0. Recorded production-length spend fixtures + targeted mutations for ALL THREE locks
    if let Some(path) = d79_spend_path {
        emit_h256_prod_fixture_cases(
            &mut out,
            path,
            "h256_79_valid_prod_d79",
            "h256_79_adv_prod_d79",
            "recorded_d79_turbo_signet_7_spend",
            [58, 58, 59],
        );
    }
    if let Some(path) = d85_spend_path {
        emit_h256_prod_fixture_cases(
            &mut out,
            path,
            "h256_85_valid_prod_d85",
            "h256_85_adv_prod_d85",
            "recorded_d85_h256_signet_7_spend",
            [58, 58, 58],
        );
    }
    if let Some(path) = d87_spend_path {
        emit_h256_prod_fixture_cases(
            &mut out,
            path,
            "h256_87_valid_prod_d87",
            "h256_87_adv_prod_d87",
            "recorded_d87_h256_signet_7_spend",
            [58, 58, 58],
        );
    }

    let threads = std::thread::available_parallelism()
        .map_or(4, std::num::NonZeroUsize::get)
        .min(16);

    // 1. Fresh valid real production tags-79-h256-turbo spends (W1a, D = [58, 59*5, 58, 59*2]) across 3 vaults
    let mut turbo_spends = Vec::new();
    for fill in [11u8, 12, 13] {
        let s = grind_h256_spend(
            LockKind::Tags79H256Turbo,
            TagsH256Layout::turbo_79(),
            fill,
            [0x70 + fill; 32],
            threads,
        );
        emit_case(
            &mut out,
            "h256_79_valid_prod_fresh",
            &format!("prod_turbo79_fill_{fill}"),
            true,
            &s.0.public().script_pubkey(),
            s.1.amount(),
            &s.2,
            0,
        );
        turbo_spends.push(s);
    }

    // 2. Fresh valid test-length tags-85-h256 spends (W2-Opt9, D = [58, 59*8], mu_cap = 4) across 4 vaults
    let mut h85_spends = Vec::new();
    for fill in [21u8, 22, 23, 24] {
        let s = grind_h256_spend(
            LockKind::Tags85H256,
            test_lengths::tags_85_h256(),
            fill,
            [0x50 + fill; 32],
            4,
        );
        emit_case(
            &mut out,
            "h256_85_valid_test_spends",
            &format!("test_h256_85_fill_{fill}"),
            true,
            &s.0.public().script_pubkey(),
            s.1.amount(),
            &s.2,
            0,
        );
        h85_spends.push(s);
    }

    // 3. Fresh valid test-length tags-87-h256 spends (W1a, D = [58, 59*8], mu_cap = 1) across 4 vaults
    let mut h87_spends = Vec::new();
    for fill in [1u8, 2, 3, 4] {
        let s = grind_h256_spend(
            LockKind::Tags87H256,
            test_lengths::tags_h256(),
            fill,
            [0x60 + fill; 32],
            4,
        );
        emit_case(
            &mut out,
            "h256_87_valid_test_spends",
            &format!("test_h256_87_fill_{fill}"),
            true,
            &s.0.public().script_pubkey(),
            s.1.amount(),
            &s.2,
            0,
        );
        h87_spends.push(s);
    }

    // 4. Valid 0x81 (SIGHASH_ALL | ANYONECANPAY) spends + sequence-flip rejection on ALL THREE locks
    for (prefix, layout81, fill, seed_byte, grind_threads) in [
        (
            "h256_79",
            TagsH256Layout::turbo_79_anyonecanpay(),
            0x79u8,
            0x79u8,
            threads,
        ),
        (
            "h256_85",
            TagsH256Layout {
                sighash_type: SIGHASH_ALL_ANYONECANPAY,
                ..test_lengths::tags_85_h256()
            },
            0x85u8,
            0x85u8,
            4,
        ),
        (
            "h256_87",
            TagsH256Layout {
                sighash_type: SIGHASH_ALL_ANYONECANPAY,
                ..test_lengths::tags_h256()
            },
            0x89u8,
            0x89u8,
            4,
        ),
    ] {
        let lock81 = TagsH256Lock::from_key(&VaultKey([fill; 32]), layout81).unwrap();
        let spk81 = lock81.public().script_pubkey();
        let (_, funding81) = make_funding_with_tag(&spk81, 100_000, fill);
        let base_tx = Transaction {
            version: Version::TWO,
            lock_time: LockTime::ZERO,
            input: vec![TxIn {
                previous_output: funding81.outpoint(),
                script_sig: ScriptBuf::new(),
                sequence: Sequence(0x8000_0000),
                witness: Witness::new(),
            }],
            output: vec![pay_output_p2wpkh(0x45, 90_000)],
        };
        let control = Control::new();
        let found = tags_h256::grind(
            &lock81,
            &base_tx,
            0,
            funding81.amount(),
            &[seed_byte; 32],
            GrindSlot::AnyoneCanPaySequence,
            &control,
            grind_threads,
        )
        .expect("tags-h256 0x81 grind");
        let wit = lock81
            .assemble_witness(&found.tx, 0, funding81.amount(), &found.sol)
            .unwrap();
        let mut signed81 = found.tx.clone();
        signed81.input[0].witness = wit;
        emit_case(
            &mut out,
            &format!("{prefix}_valid_0x81"),
            "0x81_anyonecanpay_spend",
            true,
            &spk81,
            funding81.amount(),
            &signed81,
            0,
        );
        let mut bad_seq = signed81.clone();
        bad_seq.input[0].sequence = Sequence(bad_seq.input[0].sequence.0 ^ 1);
        emit_case(
            &mut out,
            &format!("{prefix}_adv_witness_shape"),
            "0x81_sequence_flip",
            false,
            &spk81,
            funding81.amount(),
            &bad_seq,
            0,
        );
    }

    // 5. Full adversarial differential battery for ALL THREE locks
    emit_h256_lock_mutations(
        &mut out,
        "h256_79",
        &turbo_spends[0],
        &turbo_spends[1],
        &turbo_spends[2],
        0x79b2_ae3d_27d4_eb4f,
        false,
    );
    emit_h256_lock_mutations(
        &mut out,
        "h256_85",
        &h85_spends[0],
        &h85_spends[1],
        &h85_spends[2],
        0x85b2_ae3d_27d4_eb4f,
        false,
    );
    emit_h256_lock_mutations(
        &mut out,
        "h256_87",
        &h87_spends[0],
        &h87_spends[1],
        &h87_spends[2],
        0x87b2_ae3d_27d4_eb4f,
        true,
    );

    out.flush().unwrap();
}

fn main() {
    let args: Vec<String> = env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("emit-keysets") => {
            let vpath = args
                .get(2)
                .map(String::as_str)
                .expect("usage: tags80-bridge emit-keysets <vectors.json>");
            cmd_emit_keysets(vpath);
        }
        Some("emit-keysets-h256") => cmd_emit_keysets_h256(),
        Some("emit-spends") => {
            let vpath = args
                .get(2)
                .map(String::as_str)
                .expect("usage: tags80-bridge emit-spends <vectors.json> [--d80-spend <path>] [--full-group-a]");
            let full_group_a = args.iter().any(|a| a == "--full-group-a");
            let d80_spend = args
                .windows(2)
                .find(|w| w[0] == "--d80-spend")
                .map(|w| w[1].as_str());
            cmd_emit_spends(vpath, d80_spend, full_group_a);
        }
        Some("emit-spends-h256") => {
            let d79_spend = args
                .windows(2)
                .find(|w| w[0] == "--d79-spend")
                .map(|w| w[1].as_str());
            let d85_spend = args
                .windows(2)
                .find(|w| w[0] == "--d85-spend")
                .map(|w| w[1].as_str());
            let d87_spend = args
                .windows(2)
                .find(|w| w[0] == "--d87-spend")
                .map(|w| w[1].as_str());
            cmd_emit_spends_h256(d79_spend, d85_spend, d87_spend);
        }
        Some("grind-d80") => {
            let threads = args
                .windows(2)
                .find(|w| w[0] == "--threads")
                .map(|w| w[1].parse::<usize>().expect("threads"))
                .unwrap_or(8);
            cmd_grind_d80(threads);
        }
        Some("grind-d79-h256") => {
            let threads = args
                .windows(2)
                .find(|w| w[0] == "--threads")
                .map(|w| w[1].parse::<usize>().expect("threads"))
                .unwrap_or(16);
            let seed_byte = args
                .windows(2)
                .find(|w| w[0] == "--seed-byte")
                .map(|w| w[1].parse::<u8>().expect("seed-byte"))
                .unwrap_or(0x79);
            cmd_grind_h256_prod(LockKind::Tags79H256Turbo, threads, seed_byte);
        }
        Some("grind-d85-h256") => {
            let threads = args
                .windows(2)
                .find(|w| w[0] == "--threads")
                .map(|w| w[1].parse::<usize>().expect("threads"))
                .unwrap_or(32);
            let seed_byte = args
                .windows(2)
                .find(|w| w[0] == "--seed-byte")
                .map(|w| w[1].parse::<u8>().expect("seed-byte"))
                .unwrap_or(0x85);
            cmd_grind_h256_prod(LockKind::Tags85H256, threads, seed_byte);
        }
        Some("grind-d87-h256") => {
            let threads = args
                .windows(2)
                .find(|w| w[0] == "--threads")
                .map(|w| w[1].parse::<usize>().expect("threads"))
                .unwrap_or(32);
            let seed_byte = args
                .windows(2)
                .find(|w| w[0] == "--seed-byte")
                .map(|w| w[1].parse::<u8>().expect("seed-byte"))
                .unwrap_or(0x87);
            cmd_grind_h256_prod(LockKind::Tags87H256, threads, seed_byte);
        }
        Some("verify-batch") => cmd_verify_batch(),
        _ => {
            eprintln!("Usage: tags80-bridge [emit-keysets <vectors.json> | emit-keysets-h256 | emit-spends <vectors.json> [--d80-spend <path>] [--full-group-a] | emit-spends-h256 [--d79-spend <path>] [--d85-spend <path>] [--d87-spend <path>] | grind-d80 [--threads N] | grind-d79-h256 [--threads N] [--seed-byte B] | grind-d85-h256 [--threads N] [--seed-byte B] | grind-d87-h256 [--threads N] [--seed-byte B] | verify-batch]");
            std::process::exit(1);
        }
    }
}
