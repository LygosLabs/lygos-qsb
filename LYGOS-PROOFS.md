# Lygos: the SegWit lock and 2× signing, with their Lean proofs

This repository pairs Lygos's production `lygos-qsb` Rust implementation with machine-checked Lean 4 proofs for Lygos's SegWit Quantum Vault locks (`tags-80`, `tags-80-v2`, `tags-87`, and `pins-80`) and two-level (`2×`) signing:

1. **The locks:**
   - **`tags-80`** (`N = 113`, 8 positions, 3 tags): SegWit v1 Standard lock.
   - **`tags-80-v2`** (`N = 114`/bank dual-bank: `73` shared + `41` private per bank, 8 positions, 4 deferred tags, `3,592 B`): Standard Lock v2, cutting signing tries by ~4.4× over `tags-80` (~88× over `pins-80`).
   - **`tags-87`** (`N = 84` single-bank, 9 positions, 5 deferred tags, `OP_15` multisig, `2,103 B`): Standard+ Lock, raising security while remaining feasible on mobile devices.
2. **The signing search:** "two-level" (`2×`), fixing a 32-byte salt per epoch (`2^24` tries for `tags-80-v2`, `2^28` tries for `tags-80`, `tags-87`, and `pins-80`) and iterating masked `nLockTime` so each try hashes only the final BIP-143 SHA-256 block.

## The locks (`tags-80`, `tags-80-v2`, `tags-87`)

A quantum vault is spent by grinding: the device tries transactions until one hashes into a pattern the lock script accepts. The lock commits to hidden openings. A winning spend reveals a small subset of them, and the script checks that they line up in an allowed arrangement. Someone who can break ECDSA, with a quantum computer or otherwise, still has to make the lock accept *their* transaction without knowing the hidden openings. The honest signer knows the openings, so its search is far shorter.

| | Standard before (`pins-80`) | SegWit v1 (`tags-80`) | SegWit v2 (`tags-80-v2`) | Standard+ (`tags-87`) |
|---|---|---|---|---|
| Committed openings | 79 | 113 | 155 total (`73` shared + `41`/bank, `N = 114`/bank) | 84 (single-bank) |
| What a spend reveals | 9 positions, 4 pins | 8 positions, 3 tags | 8 positions, 4 deferred tags | 9 positions, 5 deferred tags |
| Average tries to spend | 2^31.79 | 2^27.46 (~20× fewer) | 2^25.31 (~4.4× fewer than `tags-80`) | 2^32.39 |
| Forgery bound (classical) | 2^-80.09 | 2^-79.999 | 2^-79.725 (all-16-key) / 2^-79.999 (matched) | 2^-82.183 (all-18-key peeling) / 2^-86.994 (matched) |
| Two-level epoch | 2^28 (`< 0.055` b) | 2^28 (`< 2.169` b) | 2^24 (`< 0.405` b) | 2^28 (`< 0.160` b) |

**What's proved for `tags-80-v2`** (`proofs/pqsb-lean/PQSB/DualBank114.lean`, `TwoLevelParams.lean`, `Script/StarCore.lean`, `Script/StarCrossKey.lean`, `Script/TagV2*.lean`, and `proofs/introspection-lean/Introspection/Script/TwoLevel/TagsV2.lean`):

- **Dual-bank cross-replay immunity:** `dualBank_no_cross_replay` and `dualBank_no_cross_replay_hasPrivate` prove an adversary cannot replay a bank-0 disclosure against bank 1 (or vice versa), and `tagV2_branch_eq_honest` binds accepted witnesses to the disclosed branch.
- **Soundness & completeness:** `tags80v2_accept_extract`, `tags80v2_forgery_80_script` (unconditional all-16-key `< 2^-79.725`), `tags80v2_forgery_80_matched_script` (`< 2^-79.999`), and `tags80v2_complete_wire`, including the `m = 4` deferred-tag stack margin proving deferred tag rolls cannot swap across the pool boundary.
- **Real bytes & real spends:** kernel-checked 282-byte body certificates (`TagV2Certificates.tagV2BodyD80Expected` / `tagV2BodyDTestExpected`) matching `src/proven.rs::TAGS80V2_BODY` byte-for-byte, plus production Bank 0 and Bank 1 spends (`proofs/pqsb-lean/scripts/tags80v2_d80_spend.json`) verified across Lean 4, Rust, and Bitcoin Core 26.0.
- **Two-level (`B = 2^24`) & fresh-nonce unforgeability:** `Introspection.Script.TwoLevel.TagsV2.unforgeable_twoLevel_tags80v2_bitcoin_B24`, `unforgeable_twoLevel_tags80v2_concrete_B24`, and `unforgeable_fresh_tags80v2_concrete` instantiate the unconditional all-16-key bound with `C = 1324/1000` (`< 0.405` bits epoch loss).

**What's proved for `tags-87`** (`proofs/pqsb-lean/PQSB/MultiPins84.lean`, `TwoLevelParams.lean`, `Script/StarCore.lean`, `Script/StarCrossKey.lean`, `Script/Tag87*.lean`, and `proofs/introspection-lean/Introspection/Script/TwoLevel/Tags87.lean`):

- **Soundness & completeness:** `tag87_fixed_tag_roll_never_touches_pool` (`m = 5` deferred-tag stack margin), `tags87_accept_extract`, `tags87_forgery_87_script` (unconditional all-18-key peeling `< 2^-82.183`), `tags87_forgery_87_matched_script` (`< 2^-86.994`), and `tags87_complete_wire`.
- **Real bytes & real spend:** kernel-checked 286-byte body certificates (`Tag87Certificates.tag87BodyD87Expected` / `tag87BodyDTestExpected`) matching `src/proven.rs::TAGS87_BODY` byte-for-byte, plus a production spend (`proofs/pqsb-lean/scripts/tags87_d87_spend.json`) verified across Lean 4, Rust, and Bitcoin Core 26.0.
- **Two-level (`B = 2^28`) & fresh-nonce unforgeability:** `Introspection.Script.TwoLevel.Tags87.unforgeable_twoLevel_tags87_bitcoin_B28`, `unforgeable_twoLevel_tags87_concrete_B28`, and `unforgeable_fresh_tags87_concrete` instantiate the unconditional all-18-key peeling bound (`tags87Alpha < 2^-82.183`; matched-key `< 2^-86.994` also certified) with `C = 1117/1000` (`< 0.160` bits epoch loss).

**What's proved for `tags-80`** (`proofs/pqsb-lean/PQSB/Script/Tag113*.lean`, headline theorems in `Tag113Main.lean`, such as `tags80_forgery_80_script` and `tags80_complete_wire`):

- **Soundness:** any witness the script accepts reveals a real arrangement of the committed openings. That gives the 2^-79.999 forgery bound.
- **Completeness:** an honest spend is accepted.
- **Real bytes:** the script's bytes are pinned by kernel-checked certificates.
- **Real spend:** a real production-size spend (`proofs/pqsb-lean/scripts/tags80_d80_spend.json`) is accepted by Bitcoin Core, by our Rust interpreter and by Lean.

**What the app does with it:**

- **Before funding:** the phone rebuilds each vault's script from the Lean byte layout, independently of our script builder. It refuses to fund if the two differ by a single byte.
- **Before releasing a spend:** a second counter, copied directly from the Lean definition of an arrangement, must find exactly one arrangement. It takes about 89 ms.

## 2× signing (`two-level`)

Each try changes something in the transaction and re-hashes the BIP-143 signature message.

- **Normal:** each try puts a fresh random 32-byte nonce in an `OP_RETURN` output. That changes the outputs hash, so every try redoes the outputs hash and the final message.
- **2×:** the 32-byte salt stays fixed for an epoch (`2^24` tries for `tags-80-v2`; `2^28` tries for `tags-87`, `tags-80`, and `pins-80`). Each try changes only the locktime instead, set to `rank XOR mask`, where the mask is a secret derived per epoch from the search seed. The locktime sits at the very end of the message, so the phone saves the hash state for everything before it and redoes only the last block. Each try costs about half as much.
- **Finality:** the input's sequence is final (`0xffffffff`), so the locktime never delays the spend. The mask keeps the locktime from revealing how many tries were made.

**Speed, compared with the old Standard lock signing Normal:**

| Lock + signing | Relative time to sign (vs `pins-80` + Normal) |
|---|---|
| Standard (`pins-80`) + Normal | 1× |
| Standard (`pins-80`) + 2× | 0.47× |
| Standard+ (`tags-87`) + 2× | ~0.71× (1.5× more tries than `pins-80`, 4-compression aligned 2×) |
| SegWit v1 (`tags-80`) + Normal | 0.054× |
| SegWit v1 (`tags-80`) + 2× | 0.029× (~35× faster) |
| **SegWit v2 (`tags-80-v2`) + 2×** | **~0.0066× (~4.4× fewer tries than `tags-80` + 2×, ~150× faster than `pins-80` + Normal)** |

Changing the salt every `2^24` or `2^28` tries instead of `2^32` costs nothing measurable (85.4 vs 85.0 M tries/s on CPU).

**What's proved** (`proofs/introspection-lean/Introspection/Script/TwoLevel/`, headline theorems `unforgeable_twoLevel_tags80v2_bitcoin_B24`, `unforgeable_twoLevel_tags87_bitcoin_B28`, `unforgeable_twoLevel_tags80_bitcoin_B28`, and `unforgeable_twoLevel_pins80_bitcoin_B28`, with `unforgeable_fresh_*_bitcoin` and `*_concrete*` alongside):

- **Same footing as Normal:** inside the model, 2× has every term Normal has. The one exception is the term for the simulated release, which is multiplied by a factor that depends on the lock and the epoch size:

  | Lock | Shipping epoch | Proved upper bound (bits) | Comparison epoch |
  |---|---|---|---|
  | `tags-80-v2` | `2^24` | `1.324` (`< 0.405` bits) | `2^28`: `9.4346` (`< 3.238` bits) |
  | `tags-87` | `2^28` | `1.117` (`< 0.160` bits) | `2^24`: `1.0071` (`< 0.011` bits) |
  | `tags-80` | `2^28` | `4.494` (`< 2.169` bits) | `2^32`: `71.05` (`< 6.151` bits) |
  | `pins-80` | `2^28` | `1.04` (`< 0.055` bits) | `2^32`: `1.73` |

  This is why `tags-80-v2` uses `2^24` and the other SegWit locks use `2^28`. The forgery-density term doesn't change.
- **Real bytes:** the model uses the literal BIP-143 byte layout our signer hashes (`Layer2.lean`), and it is proved to encode payments unambiguously.
- **Hash model:** SHA-256 is one public random oracle, shared by key derivation and every BIP-143 hash, and Bitcoin's double hash is literally that oracle applied twice (`Sha256RO.lean`). The same model covers 2× and Normal. The cost of collisions between the two stages is charged explicitly, at about 2^-174 for the tabled budgets, and leaves the loss figures above unchanged.

## What's still assumed or open

These apply to Normal as much as to 2×, and they are not evidence of an attack:

1. **Model to code.** `ConcreteRefinement.lean` proves, for each lock and both signing modes, that a changed payment Bitcoin's witness check accepts gives a forgery in the model, with the same query budgets. That rests on two named assumptions, which are hypotheses and not proofs:
   - `BitcoinCoreConsensusObligation`: Core's script evaluation, commitments, `OP_HASH160` on gate openings, and `OP_RIPEMD160` on 32-byte tags behave as modelled at the byte level (including mapping the 32-byte tag to the model's 160-bit domain).
   - `RustSignerKeygenObligation`: our Rust key generation and signer reproduce the model exactly, including every byte of the witness they disclose.
   Neither adds a hidden error term, but neither has a numerical bound yet either. Connecting a serialized P2WSH witness to the interpreter's stack is also part of applying the result.
2. **Key generation details.** Rust shuffles bucket assignments, and the witness carries 32-byte tags where Lean models 160 bits. Both are tracked separately, and both fall under the Rust assumption above.

The SHA-256d composition gap listed in the first version of this note is closed (`Sha256RO.lean`).

## Checking it yourself

Lean 4.36.0, with the same mathlib for both projects.

```sh
cd proofs/pqsb-lean && lake exe cache get && LEAN_NUM_THREADS=4 lake build && LEAN_NUM_THREADS=4 lake build pqsb-script-check
cd ../introspection-lean && lake exe cache get && LEAN_NUM_THREADS=4 lake build
# Whole-library axiom audit across PQSB and Introspection:
cd ../.. && bash proofs/audit_axioms.sh
# Kernel re-check, one module at a time:
ulimit -s 65536
(cd proofs/pqsb-lean && lake env leanchecker -v PQSB.Script.Tag113Main && lake env leanchecker -v PQSB.Script.TagV2Main && lake env leanchecker -v PQSB.Script.Tag87Main)
(cd proofs/introspection-lean && lake env leanchecker -v Introspection.Script.TwoLevel.Tags80 && lake env leanchecker -v Introspection.Script.TwoLevel.TagsV2 && lake env leanchecker -v Introspection.Script.TwoLevel.Tags87)

# Verify Rust's TAGS80_BODY, TAGS80V2_BODY, and TAGS87_BODY match Lean's certificates byte for byte:
PQSB_LEAN_DIR=proofs/pqsb-lean cargo test --locked --test proven -- --ignored
```

There is no `sorry`, `axiom` or `native_decide` anywhere in the `PQSB` or `Introspection` proof libraries, and `#print axioms` on the headline theorems shows only `propext`, `Classical.choice` and `Quot.sound`.

Rust implementation and conformance checks: [`src/tags.rs`](src/tags.rs), [`src/tags_v2.rs`](src/tags_v2.rs), [`src/tags_87.rs`](src/tags_87.rs), [`src/proven.rs`](src/proven.rs), [`src/lean_count.rs`](src/lean_count.rs), and [`tests/proven.rs`](tests/proven.rs).
