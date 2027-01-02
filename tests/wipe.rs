//! Secret temporaries leave no copy on the heap. This test binary's allocator reads every block as it is freed and
//! counts the blocks still holding a scalar's bytes: a commitment hashes the scalar's opening, and the window check
//! and the signed table sort the signed scalars, and none of them may free such a block unwiped.
#![cfg(not(target_arch = "wasm32"))]
#![allow(
    unsafe_code,
    reason = "a test allocator that reads each block before it frees it"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering};

use lygos_qsb::derive::{self, VaultKey};
use lygos_qsb::kind::test_lengths;
use lygos_qsb::predicate;
use lygos_qsb::u256::U256;
use zeroize::Zeroizing;

const NEEDLE: usize = 16;
const NEEDLES: usize = 4;

static ARMED: AtomicBool = AtomicBool::new(false);
static FOUND: AtomicUsize = AtomicUsize::new(0);
static WATCH: [[AtomicU8; NEEDLE]; NEEDLES] =
    [const { [const { AtomicU8::new(0) }; NEEDLE] }; NEEDLES];

struct Watch;

// SAFETY: every call goes straight to `System`; `dealloc` only reads the block it is handed, which is live and
// `layout.size()` bytes long until `System.dealloc` returns.
unsafe impl GlobalAlloc for Watch {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's contract, passed on.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if ARMED.load(Ordering::SeqCst) {
            // SAFETY: the block is live and `layout.size()` bytes long.
            let block = unsafe { std::slice::from_raw_parts(ptr, layout.size()) };
            for watch in &WATCH {
                let mut needle = [0u8; NEEDLE];
                for (n, w) in needle.iter_mut().zip(watch) {
                    *n = w.load(Ordering::SeqCst);
                }
                if block.windows(NEEDLE).any(|w| w == needle) {
                    FOUND.fetch_add(1, Ordering::SeqCst);
                }
            }
        }
        // SAFETY: the caller's contract, passed on.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOC: Watch = Watch;

/// The watch is process-wide: one test at a time.
static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Watch for `s` and `-s`: half of each one's big-endian bytes (as a DER opening holds them) and half of its limbs
/// as they sit in memory (as a `Vec<U256>` holds them).
fn watch(s: &U256) {
    let neg = s.neg_mod();
    let mem = |v: &U256| -> [u8; NEEDLE] {
        let mut b = [0u8; NEEDLE];
        b[..8].copy_from_slice(&v.0[1].to_ne_bytes());
        b[8..].copy_from_slice(&v.0[2].to_ne_bytes());
        b
    };
    let be = |v: &U256| -> [u8; NEEDLE] { v.to_be_bytes()[16..].try_into().unwrap() };
    for (w, needle) in WATCH.iter().zip([be(s), be(&neg), mem(s), mem(&neg)]) {
        for (a, n) in w.iter().zip(needle) {
            a.store(n, Ordering::SeqCst);
        }
    }
}

/// The unwiped blocks holding a watched scalar that `f` frees.
fn freed_with_secrets(f: impl FnOnce()) -> usize {
    FOUND.store(0, Ordering::SeqCst);
    ARMED.store(true, Ordering::SeqCst);
    f();
    ARMED.store(false, Ordering::SeqCst);
    FOUND.load(Ordering::SeqCst)
}

#[test]
fn secret_temporaries_are_wiped_before_they_are_freed() {
    let _one = SERIAL
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let layout = test_lengths::pins();
    let secrets = derive::fixtures::pins(&VaultKey([7; 32]), &layout).unwrap();
    let scalars = &secrets.scalars;
    let s = scalars[0];
    watch(&s);
    let d_max = layout.d.iter().copied().max().unwrap();
    // The commitments hash the opening `DER(r, s)`.
    assert_eq!(
        freed_with_secrets(|| {
            std::hint::black_box(derive::legacy_scalar_commitment(&s));
            std::hint::black_box(derive::pins_commitment(&s));
        }),
        0,
        "a commitment freed a copy of its scalar's opening"
    );
    // The window check sorts all 2N signed scalars.
    assert_eq!(
        freed_with_secrets(|| predicate::check_windows(scalars, d_max).unwrap()),
        0,
        "the window check freed the signed scalars"
    );
    // The signed table (kept by its caller in a wiping owner) is sorted with no scratch.
    assert_eq!(
        freed_with_secrets(|| drop(Zeroizing::new(predicate::signed_table(scalars)))),
        0,
        "sorting the signed table freed a scratch copy"
    );
    // The opening the lock keeps: its one buffer, wiped by its owner.
    assert_eq!(
        freed_with_secrets(|| drop(Zeroizing::new(derive::opening(&s)))),
        0,
        "an opening left a copy behind"
    );
    // The watch itself sees an unwiped copy.
    assert!(freed_with_secrets(|| drop(std::hint::black_box(derive::opening(&s)))) > 0);

    // Pure-SHA-256 OP_HASH256 Locks (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`):
    // deriving the vault, checking windows, and building signed tables must free zero unwiped scalar copies.
    for (idx, h256_layout) in [
        (15u8, lygos_qsb::kind::TagsH256Layout::turbo_79()),
        (16u8, lygos_qsb::kind::TagsH256Layout::prod_85()),
        (17u8, lygos_qsb::kind::TagsH256Layout::prod_87()),
    ] {
        let h256_key = VaultKey([idx; 32]);
        let probe =
            lygos_qsb::tags_h256::TagsH256Lock::from_key(&h256_key, h256_layout.clone()).unwrap();
        let s0 = probe.scalars()[0];
        let s_last = probe.scalars()[lygos_qsb::tags_h256::N_POOL - 1];
        drop(probe);
        let mut sk_msg = [0u8; 40];
        sk_msg[..32].copy_from_slice(&h256_key.0);
        sk_msg[32..].copy_from_slice(b"owner_sk");
        let owner = U256::from_be_bytes(&lygos_qsb::sha256::sha256(&sk_msg)).reduce();
        for scalar in [s0, s_last, owner] {
            watch(&scalar);
            assert_eq!(
                freed_with_secrets(|| {
                    let lock = lygos_qsb::tags_h256::TagsH256Lock::from_key(
                        &h256_key,
                        h256_layout.clone(),
                    )
                    .unwrap();
                    drop(Zeroizing::new(predicate::signed_table(lock.scalars())));
                    std::hint::black_box(lock.proven_script_pubkey().unwrap());
                    drop(lock);
                }),
                0,
                "{} freed an unwiped copy of its secrets",
                h256_layout.kind_label
            );
        }
    }

    // Zero-RIPEMD legacy (`legacy-124-h256`): scalar commitments and derivation wipe secrets.
    let lh_key = VaultKey([19; 32]);
    let lh_layout = test_lengths::legacy_h256();
    let lh_probe = derive::fixtures::legacy_h256(&lh_key, &lh_layout).unwrap();
    let lh_s0 = lh_probe.scalars[0][0];
    let lh_key_scalar = lh_probe.key;
    drop(lh_probe);
    for scalar in [lh_s0, lh_key_scalar] {
        watch(&scalar);
        assert_eq!(
            freed_with_secrets(|| {
                let sec = derive::fixtures::legacy_h256(&lh_key, &lh_layout).unwrap();
                let lock =
                    lygos_qsb::legacy_h256::LegacyH256Lock::new(lh_layout.clone(), sec).unwrap();
                drop(lock);
            }),
            0,
            "legacy-124-h256 freed an unwiped copy of its secrets"
        );
    }
}

/// Deriving, proving and dropping a heap-boxed receive lock (`VaultLock::derive_receive`) leaves no
/// unwiped heap blocks containing fragments of its first scalar (`scalars[0]`) or its ordinary
/// private key (`key`).
#[test]
fn receive_lock_derivation_wipes_its_secrets_on_drop() {
    use lygos_qsb::kind::{Layout, LockKind, VaultLock};
    use lygos_qsb::Network;

    let _one = SERIAL
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let s21 = [0x5a; 32];
    let Layout::Pins(layout) = LockKind::Tags80.layout() else {
        unreachable!()
    };
    let vk = derive::receive_key(&s21, Network::Mainnet, LockKind::Tags80, 0).unwrap();
    let secrets = derive::fixtures::pins(&vk, &layout).unwrap();
    let watched = [
        ("first scalar", secrets.scalars[0]),
        ("ordinary private key", secrets.key),
    ];
    drop(secrets);
    drop(vk);
    for (what, secret) in watched {
        watch(&secret);
        assert_eq!(
            freed_with_secrets(|| {
                let lock =
                    VaultLock::derive_receive(&s21, Network::Mainnet, LockKind::Tags80, 0).unwrap();
                std::hint::black_box(lock.funding_script_pubkey().unwrap());
                drop(lock);
            }),
            0,
            "receive lock derivation freed an unwiped copy of its {what}"
        );
    }
}

/// A job's bytes carry its signed scalars. A legacy-124 subset job runs past the writer's first buffer, and growing it
/// must not leave a copy of the scalars in the buffer it leaves; nor may the job's id, which encodes it again.
#[test]
fn job_bytes_leave_no_copy_of_the_scalars_behind() {
    use bitcoin::hashes::Hash;
    use bitcoin::{Amount, OutPoint, ScriptBuf, TxOut, Txid};
    use lygos_qsb::job;
    use lygos_qsb::kind::{Family, Layout, LockKind};
    use lygos_qsb::legacy::LegacyLock;
    use lygos_qsb::spend::SpendTemplate;

    let Layout::Legacy(layout) = LockKind::Legacy124.layout() else {
        unreachable!()
    };
    let lock = LegacyLock::new(
        layout.clone(),
        derive::fixtures::legacy(&VaultKey([9; 32]), &layout).unwrap(),
    )
    .unwrap();
    let mut spk = vec![0x00, 0x14];
    spk.extend([0x22; 20]);
    let out = TxOut {
        value: Amount::from_sat(90_000),
        script_pubkey: ScriptBuf::from_bytes(spk),
    };
    let funding = OutPoint {
        txid: Txid::from_byte_array([0x11; 32]),
        vout: 3,
    };
    let tpl = SpendTemplate::new(Family::Legacy, funding, 100_000, vec![out]).unwrap();
    let (j, _) = job::legacy_subset_job(&lock, &tpl.tx(&[5; 32]), 1, &[]).unwrap();
    let _one = SERIAL
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let len = j.to_bytes().len();
    assert!(len > 16_384, "a job of {len} bytes fits the first buffer");
    // The first and the last key: the first is written before any growth, the last may be.
    for k in [j.keys[0], j.keys[j.keys.len() - 1]] {
        watch(&k);
        assert_eq!(
            freed_with_secrets(|| {
                drop(std::hint::black_box(j.to_bytes()));
                std::hint::black_box(j.id());
            }),
            0,
            "serializing the job freed a copy of its scalars"
        );
    }
}

/// `tags-79-h256-turbo`, `tags-85-h256`, and `tags-87-h256` vault derivation (`VaultLock::derive`),
/// epoch and nonce jobs, and witness assembly wipe all secret scalars, `owner_sk`, tag openings,
/// and job bytes on drop.
#[test]
fn tags_h256_jobs_and_witness_assembly_wipe_secrets() {
    use bitcoin::hashes::Hash;
    use bitcoin::{Amount, OutPoint, ScriptBuf, TxOut, Txid};
    use lygos_qsb::job;
    use lygos_qsb::kind::{Family, LockKind, VaultLock};
    use lygos_qsb::spend::{EpochWidth, SearchSeed, SpendMode, SpendTemplate};
    use lygos_qsb::Network;

    let _one = SERIAL
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);

    let mut spk = vec![0x00, 0x14];
    spk.extend([0x33; 20]);
    let out = TxOut {
        value: Amount::from_sat(90_000),
        script_pubkey: ScriptBuf::from_bytes(spk),
    };
    let funding = OutPoint {
        txid: Txid::from_byte_array([0x1a; 32]),
        vout: 0,
    };
    let seed = SearchSeed::saved([0x45; 32]);
    let s21 = [0x62; 32];

    for kind in [
        LockKind::Tags79H256Turbo,
        LockKind::Tags85H256,
        LockKind::Tags87H256,
    ] {
        let VaultLock::TagsH256(probe) =
            VaultLock::derive(&s21, Network::Mainnet, kind, 0).unwrap()
        else {
            unreachable!()
        };
        let tpl_epoch = SpendTemplate::new(Family::Pins, funding, 100_000, vec![out.clone()])
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap()
            .with_width(EpochWidth::for_kind(kind));
        let tpl_nonce =
            SpendTemplate::new(Family::Pins, funding, 100_000, vec![out.clone()]).unwrap();
        let ep = job::tags_h256_epoch_job(&probe, &tpl_epoch, &seed, 0).unwrap();
        let keys = [
            ep.keys[0],
            ep.keys[ep.keys.len() - 1],
            probe.scalars()[0],
            probe.scalars()[lygos_qsb::tags_h256::N_POOL - 1],
        ];
        drop(ep);
        drop(probe);
        for k in keys {
            watch(&k);
            assert_eq!(
                freed_with_secrets(|| {
                    let VaultLock::TagsH256(lock) =
                        VaultLock::derive(&s21, Network::Mainnet, kind, 0).unwrap()
                    else {
                        unreachable!()
                    };
                    std::hint::black_box(lock.proven_script_pubkey().unwrap());
                    let j_ep = job::tags_h256_epoch_job(&lock, &tpl_epoch, &seed, 0).unwrap();
                    drop(std::hint::black_box(j_ep.to_bytes()));
                    std::hint::black_box(j_ep.id());
                    drop(j_ep);
                    let j_n = job::tags_h256_nonce_job(&lock, &tpl_nonce, &seed).unwrap();
                    drop(std::hint::black_box(j_n.to_bytes()));
                    std::hint::black_box(j_n.id());
                    drop(j_n);
                    drop(lock);
                }),
                0,
                "{kind} vault or job bytes freed an unwiped scalar"
            );
        }
    }

    // Witness assembly (owner_sk + tag openings + Sigmas) wipes all secret temporaries (both W1a & W2-Opt9).
    for (fill, kind, layout) in [
        (0x75u8, LockKind::Tags87H256, test_lengths::tags_h256()),
        (0x76u8, LockKind::Tags85H256, test_lengths::tags_85_h256()),
    ] {
        let vk = VaultKey([fill; 32]);
        let lock = lygos_qsb::tags_h256::TagsH256Lock::from_key(&vk, layout).unwrap();
        let fu = lygos_qsb::spend::Funding::unverified(
            funding,
            TxOut {
                value: Amount::from_sat(100_000),
                script_pubkey: ScriptBuf::from_bytes(lock.public().script_pubkey()),
            },
        );
        let tpl = SpendTemplate::for_kind(kind, &fu, vec![out.clone()])
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap();
        let base = tpl.tx_with(&[0u8; 32], 0);
        let found = lygos_qsb::tags_h256::grind(
            &lock,
            &base,
            0,
            fu.amount(),
            &[0x67; 32],
            lygos_qsb::tags_h256::GrindSlot::Mode5LockTime,
            &lygos_qsb::search::Control::new(),
            2,
        )
        .unwrap();
        let mut sk_msg = [0u8; 40];
        sk_msg[..32].copy_from_slice(&vk.0);
        sk_msg[32..].copy_from_slice(b"owner_sk");
        let owner = U256::from_be_bytes(&lygos_qsb::sha256::sha256(&sk_msg)).reduce();
        let tag_scalar = lock.scalars()[found.sol.tags[0]];
        let unused_idx = (0..lygos_qsb::tags_h256::N_POOL)
            .find(|i| !found.sol.entries.contains(i) && !found.sol.tags.contains(i))
            .unwrap();
        let unused_scalar = lock.scalars()[unused_idx];
        for (label, secret) in [
            ("owner_sk", owner),
            ("tag_scalar", tag_scalar),
            ("unused_scalar", unused_scalar),
        ] {
            watch(&secret);
            assert_eq!(
                freed_with_secrets(|| {
                    let w = lock
                        .assemble_witness(&found.tx, 0, fu.amount(), &found.sol)
                        .unwrap();
                    drop(std::hint::black_box(w));
                }),
                0,
                "{kind} witness assembly freed an unwiped {label}"
            );
        }
    }
}
