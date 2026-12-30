//! Rust bridge for workstream (d) of the tags-80 Lean 4 proof:
//! - `emit-keysets <vectors.json>`: emits `vectors.json` scripts (verified against `lygos-qsb`)
//!   plus fresh key sets from `lygos_qsb::kind::VaultLock::derive`, `PinsLock`, and `tags::script_of`.
//! - `emit-spends <vectors.json> [--full-group-a]`: emits valid and adversarial tags-80 / tags-test
//!   spends (including `group_a_and_position_0_past_the_pool_fail`), evaluated under both
//!   `lygos_qsb::interp::verify_input` (PRE_TAPROOT consensus flags) and
//!   `bitcoinconsensus::verify_with_flags` (`VERIFY_ALL_PRE_TAPROOT`).
//! - `verify-batch`: reads `<spk_hex> <amount> <tx_hex> <input_index>` on stdin and writes
//!   `<interp_bit> <core_bit>` per line.

use std::env;
use std::fs;
use std::io::{self, BufRead, Write};

use bitcoin::absolute::LockTime;
use bitcoin::consensus::{deserialize, serialize};
use bitcoin::hashes::{hash160, ripemd160, sha256, Hash};
use bitcoin::transaction::Version;
use bitcoin::{Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Txid, Witness};
use bitcoinconsensus::{verify_with_flags, VERIFY_ALL_PRE_TAPROOT};
use lygos_qsb::derive::{self, VaultKey};
use lygos_qsb::interp::{verify_input, Flags};
use lygos_qsb::kind::{test_lengths, Family, Layout, LockKind, VaultLock};
use lygos_qsb::pins::{self, PinsLock};
use lygos_qsb::script::{decode_num, encode_num};
use lygos_qsb::search::{self, Control, Options, Outcome};
use lygos_qsb::spend::{nonce_at, Funding, SearchSeed, SpendTemplate};
use lygos_qsb::tags::{self, H, N};
use lygos_qsb::tx::p2wsh_script_pubkey;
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
            Layout::Legacy(_) => panic!("expected pins layout"),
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
    let tpl = template();
    let seed = SearchSeed::saved(SEED);
    let mut base_spends: Vec<(u8, PinsLock, Transaction, Vec<(usize, i8)>, u64)> = Vec::new();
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
                for _ in 0..pad_bytes {
                    enc.push(0x00);
                }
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
        Some("grind-d80") => {
            let threads = args
                .windows(2)
                .find(|w| w[0] == "--threads")
                .map(|w| w[1].parse::<usize>().expect("threads"))
                .unwrap_or(8);
            cmd_grind_d80(threads);
        }
        Some("verify-batch") => cmd_verify_batch(),
        _ => {
            eprintln!("Usage: tags80-bridge [emit-keysets <vectors.json> | emit-spends <vectors.json> [--d80-spend <path>] [--full-group-a] | grind-d80 [--threads N] | verify-batch]");
            std::process::exit(1);
        }
    }
}
