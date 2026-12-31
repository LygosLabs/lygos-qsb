//! Full spends at real lengths, again and again: search, sign, then the gate (this crate's interpreter, consensus and
//! standard rules). Prints each run, then p50 and p95 of the time to a checked spend and the tries a second.
//!
//! ```text
//! cargo run --release --example bench -- [kind|both] [runs] [threads] [first run] [fresh|two-level]
//! cargo run --release --example bench -- rates [threads]
//! cargo run --release --example bench -- sizes
//! cargo run --release --example bench -- accept [pins-80|mpins-80-dev|tags-80] [log2 tries] [threads] [seed]
//! ```
//!
//! `rates` times each shipped lock kind and signing mode over a fixed range (`fresh` and `two-level`), plus `legacy-124`
//! nonce and subset modes. `sizes` prints exact witness/bare script byte lengths, consensus opcode counts (non-push ops
//! plus `OP_CHECKMULTISIG[VERIFY]` pubkey counts), and 1-in 1-out P2WPKH spend vsize bounds for every shipped lock.
//! `accept` scans one job over `2^log2 tries` nonces at real lengths and counts candidates and accepted spends.
//!
//! The vaults come from public test keys and the job seeds from the run number: nothing here is a secret.

#![allow(clippy::float_arithmetic, reason = "timings and rates to print")]

use std::time::Instant;

use bitcoin::absolute::LockTime;
use bitcoin::transaction::Version;
use bitcoin::{Amount, ScriptBuf, Transaction, TxOut};
use lygos_qsb::kind::{LockKind, VaultLock};
use lygos_qsb::search::{self, Control, Options, Outcome};
use lygos_qsb::sha256::{self, sha256};
use lygos_qsb::spend::{Funding, SearchSeed, SpendMode, SpendTemplate};
use lygos_qsb::{gate, job, Network, QsbError};

/// The vault's funding: an output of 100,000 sats to `spk` in a transaction of its own, read back through its txid
/// as the wallet reads a real one.
fn fund(spk: &[u8]) -> Result<Funding, QsbError> {
    let tx = Transaction {
        version: Version(2),
        lock_time: LockTime::ZERO,
        input: vec![],
        output: vec![TxOut {
            value: Amount::from_sat(100_000),
            script_pubkey: ScriptBuf::from_bytes(spk.to_vec()),
        }],
    };
    Funding::from_tx(&tx, 0)
}

/// One P2WPKH payment of 90,000 sats from the funding, using `kind`'s family and epoch width.
fn template(kind: LockKind, funding: &Funding) -> Result<SpendTemplate, QsbError> {
    let mut spk = vec![0x00, 0x14];
    spk.extend([0x22; 20]);
    let out = TxOut {
        value: Amount::from_sat(90_000),
        script_pubkey: ScriptBuf::from_bytes(spk),
    };
    SpendTemplate::for_kind(kind, funding, vec![out])
}

struct Run {
    secs: f64,
    tries: u64,
    k: u64,
}

fn percentile(sorted: &[f64], p: f64) -> f64 {
    let Some(last) = sorted.len().checked_sub(1) else {
        return f64::NAN;
    };
    #[allow(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        clippy::cast_precision_loss,
        reason = "an index into a short list"
    )]
    let i = ((last as f64) * p).round() as usize;
    sorted.get(i.min(last)).copied().unwrap_or(f64::NAN)
}

/// Vault 0 of `kind` on regtest under a public test SLIP-21 key.
fn vault(kind: LockKind) -> Result<VaultLock, QsbError> {
    VaultLock::derive(
        &sha256(b"lygos-qsb bench slip21"),
        Network::Regtest,
        kind,
        0,
    )
}

fn one(kind: LockKind, run: u64, mode: SpendMode, opts: &Options) -> Result<Run, QsbError> {
    let seed = SearchSeed::saved(sha256(
        &[b"lygos-qsb bench".as_slice(), &run.to_le_bytes()].concat(),
    ));
    let control = Control::new();
    let start = Instant::now();
    let k = match vault(kind)? {
        VaultLock::Legacy(lock) => {
            let funding = fund(&lock.public().script)?;
            let tpl = template(kind, &funding)?;
            let Outcome::Found(f) = search::legacy(&lock, &tpl, &seed, None, &control, opts)?
            else {
                return Err(QsbError::Job("cancelled".into()));
            };
            let signed = lock.assemble(&f.tx, &funding, &f.choice)?;
            gate::verify_legacy(lock.public(), &funding, &signed)?;
            f.k
        }
        VaultLock::Pins(lock) => {
            let funding = fund(&lock.public().script_pubkey())?;
            let tpl = template(kind, &funding)?.with_mode(mode)?;
            let Outcome::Found(f) = search::pins(&lock, &tpl, &seed, None, &control, opts)? else {
                return Err(QsbError::Job("cancelled".into()));
            };
            let signed = lock.assemble_as(&f.tx, &funding, &f.sol, mode)?;
            gate::verify_pins_as(lock.public(), &funding, &signed, mode)?;
            f.k
        }
        VaultLock::TagsV2(lock) => {
            let funding = fund(&lock.public().script_pubkey())?;
            let tpl = template(kind, &funding)?.with_mode(mode)?;
            let Outcome::Found(f) = search::tags_v2(&lock, &tpl, &seed, None, &control, opts)?
            else {
                return Err(QsbError::Job("cancelled".into()));
            };
            let signed = lock.assemble_as(&f.tx, &funding, &f.sol, mode)?;
            gate::verify_tags_v2_as(lock.public(), &funding, &signed, mode)?;
            f.k
        }
        VaultLock::Tags87(lock) => {
            let funding = fund(&lock.public().script_pubkey())?;
            let tpl = template(kind, &funding)?.with_mode(mode)?;
            let Outcome::Found(f) = search::tags_87(&lock, &tpl, &seed, None, &control, opts)?
            else {
                return Err(QsbError::Job("cancelled".into()));
            };
            let signed = lock.assemble_as(&f.tx, &funding, &f.sol, mode)?;
            gate::verify_tags_87_as(lock.public(), &funding, &signed, mode)?;
            f.k
        }
        VaultLock::TagsH256(lock) => {
            let funding = fund(&lock.public().script_pubkey())?;
            let tpl = template(kind, &funding)?.with_mode(mode)?;
            let Outcome::Found(f) = search::tags_h256(&lock, &tpl, &seed, None, &control, opts)?
            else {
                return Err(QsbError::Job("cancelled".into()));
            };
            let signed = lock.assemble_as(&f.tx, &funding, &f.sol, mode)?;
            gate::verify_tags_h256_as(lock.public(), &funding, &signed, mode)?;
            f.k
        }
    };
    Ok(Run {
        secs: start.elapsed().as_secs_f64(),
        tries: control.done(),
        k,
    })
}

fn segwit_rate_jobs(
    kind: LockKind,
    seed: &SearchSeed,
) -> Result<[(&'static str, job::Job, u64, u64); 2], QsbError> {
    const N: u64 = 200_000_000;
    let (fresh_label, two_label, fresh_job, two_job) = match vault(kind)? {
        VaultLock::Pins(lock) => {
            let tpl = template(kind, &fund(&lock.public().script_pubkey())?)?;
            let two_tpl = tpl.clone().with_mode(SpendMode::TwoLevel)?;
            let labels = match kind {
                LockKind::Pins80 => ("pins-80 nonce (fresh)", "pins-80 epoch (two-level)"),
                _ => ("tags-80 nonce (fresh)", "tags-80 epoch (two-level)"),
            };
            (
                labels.0,
                labels.1,
                job::pins_nonce_job(&lock, &tpl, seed)?,
                job::pins_epoch_job(&lock, &two_tpl, seed, 0)?,
            )
        }
        VaultLock::TagsV2(lock) => {
            let tpl = template(kind, &fund(&lock.public().script_pubkey())?)?;
            let two_tpl = tpl.clone().with_mode(SpendMode::TwoLevel)?;
            (
                "tags-80-v2 nonce (fresh)",
                "tags-80-v2 epoch (two-level)",
                job::tags_v2_nonce_job(&lock, &tpl, seed)?,
                job::tags_v2_epoch_job(&lock, &two_tpl, seed, 0)?,
            )
        }
        VaultLock::Tags87(lock) => {
            let tpl = template(kind, &fund(&lock.public().script_pubkey())?)?;
            let two_tpl = tpl.clone().with_mode(SpendMode::TwoLevel)?;
            (
                "tags-87 nonce (fresh)",
                "tags-87 epoch (two-level)",
                job::tags_87_nonce_job(&lock, &tpl, seed)?,
                job::tags_87_epoch_job(&lock, &two_tpl, seed, 0)?,
            )
        }
        VaultLock::TagsH256(lock) => {
            let tpl = template(kind, &fund(&lock.public().script_pubkey())?)?;
            let two_tpl = tpl.clone().with_mode(SpendMode::TwoLevel)?;
            let labels = match kind {
                LockKind::Tags79H256Turbo => (
                    "tags-79-h256-turbo nonce (fresh)",
                    "tags-79-h256-turbo epoch (two-level)",
                ),
                _ => (
                    "tags-87-h256 nonce (fresh)",
                    "tags-87-h256 epoch (two-level)",
                ),
            };
            (
                labels.0,
                labels.1,
                job::tags_h256_nonce_job(&lock, &tpl, seed)?,
                job::tags_h256_epoch_job(&lock, &two_tpl, seed, 0)?,
            )
        }
        VaultLock::Legacy(_) => return Err(QsbError::Job("expected SegWit kind".into())),
    };
    Ok([(fresh_label, fresh_job, 0, N), (two_label, two_job, 0, N)])
}

fn rates(opts: &Options) -> Result<(), QsbError> {
    let seed = SearchSeed::saved(sha256(b"lygos-qsb bench rates"));
    let mut jobs = Vec::new();
    for kind in [
        LockKind::Tags79H256Turbo,
        LockKind::Tags87H256,
        LockKind::Tags80V2,
        LockKind::Tags87,
        LockKind::Tags80,
        LockKind::Pins80,
    ] {
        jobs.extend(segwit_rate_jobs(kind, &seed)?);
    }
    let VaultLock::Legacy(legacy) = vault(LockKind::Legacy124)? else {
        return Err(QsbError::Job("legacy-124".into()));
    };
    let tpl = template(LockKind::Legacy124, &fund(&legacy.public().script)?)?;
    let tx = tpl.tx(&[7; 32]);
    jobs.push((
        "legacy-124 nonce",
        job::legacy_nonce_job(&legacy, &tpl, &seed)?,
        0,
        200_000_000,
    ));
    jobs.push((
        "legacy-124 subset (rep 1)",
        job::legacy_subset_job(&legacy, &tx, 1, &[])?.0,
        0,
        50_000_000,
    ));
    for (name, j, from, to) in jobs {
        let control = Control::new();
        let start = Instant::now();
        let hits = search::scan(&j, from, to, &control, opts)?.unwrap_or_default();
        let secs = start.elapsed().as_secs_f64();
        #[allow(clippy::cast_precision_loss, reason = "a rate to print")]
        let rate = (to - from) as f64 / secs / 1e6;
        println!(
            "{name}: {} tries in {secs:.2} s, {rate:.1} M tries/s, {} candidates",
            to - from,
            hits.len()
        );
    }
    Ok(())
}

/// Count Bitcoin Core consensus ops for a script whose `OP_CHECKMULTISIG[VERIFY]` opcodes are immediately preceded by
/// `OP_1..OP_16` (all shipped PQSB scripts). Returns `(static_non_push_ops, consensus_ops_with_cms_keys)`.
fn count_script_ops(bytes: &[u8]) -> (usize, usize) {
    use bitcoin::opcodes::all::{
        OP_CHECKMULTISIG, OP_CHECKMULTISIGVERIFY, OP_PUSHNUM_1, OP_PUSHNUM_16,
    };
    use bitcoin::script::{Instruction, Script};

    let mut static_ops = 0usize;
    let mut cms_keys = 0usize;
    let mut prev_small_num: Option<usize> = None;
    for ins in Script::from_bytes(bytes).instructions() {
        let Ok(ins) = ins else { break };
        match ins {
            Instruction::PushBytes(_) => prev_small_num = None,
            Instruction::Op(op) => {
                let b = op.to_u8();
                if b > OP_PUSHNUM_16.to_u8() {
                    static_ops += 1;
                    if op == OP_CHECKMULTISIG || op == OP_CHECKMULTISIGVERIFY {
                        if let Some(n) = prev_small_num {
                            cms_keys += n;
                        }
                    }
                    prev_small_num = None;
                } else if (OP_PUSHNUM_1.to_u8()..=OP_PUSHNUM_16.to_u8()).contains(&b) {
                    prev_small_num = Some(usize::from(b - OP_PUSHNUM_1.to_u8() + 1));
                } else {
                    prev_small_num = None;
                }
            }
        }
    }
    (static_ops, static_ops + cms_keys)
}

fn sizes() -> Result<(), QsbError> {
    let p2wpkh = {
        let mut s = vec![0x00, 0x14];
        s.extend([0x22; 20]);
        s
    };
    let shipped = [
        LockKind::Tags79H256Turbo,
        LockKind::Tags87H256,
        LockKind::Tags80V2,
        LockKind::Tags87,
        LockKind::Tags80,
        LockKind::Pins80,
        LockKind::Legacy124,
    ];
    println!(
        "{:<20} {:>10} {:>10} {:>13} {:>14}",
        "kind", "script_B", "static_op", "consensus_op", "spend_vsize_B"
    );
    for kind in shipped {
        let script = match vault(kind)? {
            VaultLock::Legacy(l) => l.public().script.clone(),
            VaultLock::Pins(l) => l.public().script.clone(),
            VaultLock::TagsV2(l) => l.public().script.clone(),
            VaultLock::Tags87(l) => l.public().script.clone(),
            VaultLock::TagsH256(l) => l.public().script.clone(),
        };
        let (static_ops, consensus_ops) = count_script_ops(&script);
        let mode = if kind == LockKind::Legacy124 {
            SpendMode::Fresh
        } else {
            SpendMode::TwoLevel
        };
        let vsize = kind.spend_vsize_bound_as(&[p2wpkh.as_slice()], mode)?;
        println!(
            "{:<20} {:>10} {:>10} {:>13} {:>14}",
            kind.id(),
            script.len(),
            static_ops,
            consensus_ops,
            vsize
        );
    }
    Ok(())
}

/// The acceptance per try of a pins kind at real lengths: one job over `2^bits` nonces, its candidates through the
/// signer's own test.
fn accept(kind: LockKind, bits: u32, seed: u64, opts: &Options) -> Result<(), QsbError> {
    let VaultLock::Pins(lock) = vault(kind)? else {
        return Err(QsbError::Job("a pins kind".into()));
    };
    let tpl = template(kind, &fund(&lock.public().script_pubkey())?)?;
    let job_seed = SearchSeed::saved(sha256(
        &[b"lygos-qsb bench accept".as_slice(), &seed.to_le_bytes()].concat(),
    ));
    let j = job::pins_nonce_job(&lock, &tpl, &job_seed)?;
    let total = 1u64 << bits;
    let step = 1u64 << 30;
    let (mut candidates, mut accepted) = (0u64, 0u64);
    let start = Instant::now();
    let mut from = 0;
    while from < total {
        let to = (from + step).min(total);
        let hits = search::scan(&j, from, to, &Control::new(), opts)?.unwrap_or_default();
        for h in &hits {
            candidates += 1;
            let tx = tpl.tx(&job_seed.nonce(h.index));
            if lock.try_tx(&tx, tpl.amount)?.is_some() {
                accepted += 1;
            }
        }
        from = to;
        #[allow(clippy::cast_precision_loss, reason = "a rate to print")]
        let rate = from as f64 / start.elapsed().as_secs_f64() / 1e6;
        println!("{kind} seed {seed}: {from} tries, {candidates} candidates, {accepted} accepted, {rate:.1} M tries/s");
    }
    #[allow(clippy::cast_precision_loss, reason = "a rate to print")]
    let log2 = (accepted as f64 / total as f64).log2();
    println!(
        "{kind}: 2^{bits} tries, {candidates} candidates, {accepted} accepted: 2^{log2:.2} a try, {:.1} s",
        start.elapsed().as_secs_f64()
    );
    Ok(())
}

fn main() -> Result<(), QsbError> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("accept") {
        let kind = LockKind::from_id(args.get(1).map_or("mpins-80-dev", String::as_str))?;
        let bits: u32 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(32);
        let mut opts = Options::default();
        if let Some(t) = args.get(3).and_then(|s| s.parse().ok()) {
            opts.threads = t;
        }
        let seed: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(0);
        return accept(kind, bits, seed, &opts);
    }
    if args.first().map(String::as_str) == Some("sizes") {
        return sizes();
    }
    if args.first().map(String::as_str) == Some("rates") {
        let mut opts = Options::default();
        if let Some(t) = args.get(1).and_then(|s| s.parse().ok()) {
            opts.threads = t;
        }
        println!(
            "sha256 backend {:?}, {} threads",
            sha256::backend(),
            opts.threads
        );
        return rates(&opts);
    }
    let which = args.first().map_or("both", String::as_str);
    let runs: u64 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(5);
    let mut opts = Options::default();
    if let Some(t) = args
        .get(2)
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&t| t > 0)
    {
        opts.threads = t;
    }
    let first: u64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0);
    let mode = match args.get(4).map(String::as_str) {
        Some("two-level") => SpendMode::TwoLevel,
        Some("fresh-aligned") => SpendMode::FreshAligned,
        _ => SpendMode::Fresh,
    };
    let kinds: Vec<LockKind> = match which {
        "both" => vec![
            LockKind::from_id("legacy-124")?,
            LockKind::from_id("pins-80")?,
        ],
        id => vec![LockKind::from_id(id)?],
    };
    println!(
        "sha256 backend {:?}, {} threads, mode {}",
        sha256::backend(),
        opts.threads,
        mode.id()
    );
    for kind in kinds {
        let mut secs = Vec::new();
        let (mut tries, mut total) = (0u64, 0f64);
        for run in first..first + runs {
            let r = one(kind, run, mode, &opts)?;
            #[allow(clippy::cast_precision_loss, reason = "a rate to print")]
            let rate = r.tries as f64 / r.secs;
            println!(
                "{} run {run}: {:.2} s, nonce {}, {} tries, {:.1} M tries/s",
                kind.id(),
                r.secs,
                r.k,
                r.tries,
                rate / 1e6
            );
            secs.push(r.secs);
            tries += r.tries;
            total += r.secs;
        }
        secs.sort_by(f64::total_cmp);
        #[allow(clippy::cast_precision_loss, reason = "a rate to print")]
        let rate = tries as f64 / total;
        println!(
            "{}: {runs} spends, p50 {:.2} s, p95 {:.2} s, {:.1} M tries/s",
            kind.id(),
            percentile(&secs, 0.5),
            percentile(&secs, 0.95),
            rate / 1e6
        );
    }
    Ok(())
}
