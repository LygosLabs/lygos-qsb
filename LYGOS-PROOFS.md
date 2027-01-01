# Lygos: the SegWit lock and 2× signing, with their Lean proofs

This repository pairs Lygos's production `lygos-qsb` Rust implementation with machine-checked Lean 4 proofs for Lygos's SegWit Quantum Vault locks (`tags-79-h256-turbo`, `tags-87-h256`, `tags-80-v2`, `tags-87`, `tags-80`, and `pins-80`) and two-level (`2×`) signing:

1. **The locks:**
   - **`tags-79-h256-turbo`** (`N = 84` single-bank, 9 positions, 5 deferred tags, `OP_15` multisig, `OP_HASH256` + `OP_SHA256`, **zero RIPEMD-160**, `3,111 B`): Turbo zero-RIPEMD lock eliminating 160-bit RIPEMD-160 commitments (`~124.8 b` multi-target Grover at rest) while signing in `~10.88M` expected tries (~`167 ms` on iPhone A18 Pro).
   - **`tags-87-h256`** (`N = 84` single-bank, 9 positions, 5 deferred tags, `OP_15` multisig, balanced `3×58` `D = [58, 59×5, 58, 59, 58]`, `OP_HASH256` + `OP_SHA256`, **zero RIPEMD-160**, `3,111 B`): Standard+ zero-RIPEMD lock matching `tags-87` grinding speed while eliminating 160-bit commitments (`~124.8 b` Grover at rest) and closing the cross-key peeling gap to **`2^-86.843` unconditional all-18-key** (`2^-86.850` matched) with exact Dual-52 alignment (`D_6 = 244 B / D_9 = 180 B`).
   - **`tags-80-v2`** (`N = 114`/bank dual-bank: `73` shared + `41` private per bank, 8 positions, 4 deferred tags, `3,592 B`): Standard Lock v2, cutting signing tries by ~4.4× over `tags-80` (~88× over `pins-80`).
   - **`tags-87`** (`N = 84` single-bank, 9 positions, 5 deferred tags, `OP_15` multisig, `2,103 B`): Standard+ Lock, raising security while remaining feasible on mobile devices.
   - **`tags-80`** (`N = 113`, 8 positions, 3 tags): SegWit v1 Standard lock.
2. **The signing search:** "two-level" (`2×`), fixing a 32-byte salt per epoch (`2^20` tries for `tags-79-h256-turbo`, `2^24` tries for `tags-80-v2`, `2^28` tries for `tags-87-h256`, `tags-87`, `tags-80`, and `pins-80`) and iterating masked `nLockTime` so each try hashes only the final BIP-143 SHA-256 block.

## The locks (`tags-79-h256-turbo`, `tags-87-h256`, `tags-80-v2`, `tags-87`, `tags-80`)

A quantum vault is spent by grinding: the device tries transactions until one hashes into a pattern the lock script accepts. The lock commits to hidden openings. A winning spend reveals a small subset of them, and the script checks that they line up in an allowed arrangement. Someone who can break ECDSA, with a quantum computer or otherwise, still has to make the lock accept *their* transaction without knowing the hidden openings. The honest signer knows the openings, so its search is far shorter.

| | `pins-80` | `tags-80` | `tags-80-v2` | `tags-87` | `tags-79-h256-turbo` | `tags-87-h256` |
|---|---|---|---|---|---|---|
| Opening / tag hash | `HASH160` / `RIPEMD160` | `HASH160` / `RIPEMD160` | `HASH160` / `RIPEMD160` | `HASH160` / `RIPEMD160` | **`HASH256` / `SHA256` (zero RIPEMD)** | **`HASH256` / `SHA256` (zero RIPEMD)** |
| Committed openings | 79 | 113 | 155 total (`73` shared + `41`/bank) | 84 (single-bank) | 84 (single-bank) | 84 (single-bank) |
| What a spend reveals | 9 pos, 4 pins | 8 pos, 3 tags | 8 pos, 4 deferred tags | 9 pos, 5 deferred tags | 9 pos, 5 deferred tags | 9 pos, 5 deferred tags |
| Average tries to spend | 2^31.79 | 2^27.46 | 2^25.31 | 2^31.37 (~2.77B) | **2^23.37 (~10.88M)** | 2^31.37 (~2.77B) |
| Forgery bound (classical) | 2^-80.09 | 2^-79.999 | **2^-79.9988 RO** (`2^-79.725` worst) | **2^-86.854 RO** (`2^-82.183` worst) | **2^-78.999 RO** (`2^-78.854` worst) | **2^-86.999 RO** (`2^-86.843` worst) |
| Two-level epoch (`p_valid`) | 2^28 (`< 0.055` b) | 2^28 (`< 1.338` b) | 2^24 (`< 0.353` b) | 2^28 (`< 0.108` b) | **2^20 (`< 0.108` b) / 2^21 (`< 0.212` b)** | **2^28 (`< 0.108` b)** |

**What's proved for `tags-79-h256-turbo` and `tags-87-h256`** (`proofs/pqsb-lean/PQSB/MultiPins84.lean`, `TwoLevelParams.lean`, `Script/TagsH256Certificates.lean`, `Script/TagH256*.lean`, and `proofs/introspection-lean/Introspection/Script/TwoLevel/TagsH256.lean`):

- **Zero RIPEMD-160 & exact bytecode:** `tagH256_noRipemd`, `tagH256Script_d79_cert`, and `tagH256Script_d87_cert` prove both `3,111 B ≤ 3,600 B`, `201 ≤ 201` consensus ops scripts parse cleanly with zero `OP_RIPEMD160` (`0xa6`) and zero `OP_HASH160` (`0xa9`) opcodes, Dual-52 `D_6 = 244 B` / `D_9 = 180 B` alignment (`tagH256_d6_d9_alignment`), zero DER dead-zone hits in `[64..=73]`, and `m = 5` deferred-tag stack isolation (`tagH256_fixed_tag_roll_never_touches_pool`).
- **Tight unconditional all-18-key soundness & completeness:** `tagH256_accept_extract` extracts all 9 32-byte `OP_HASH256` openings, 5 32-byte `OP_SHA256` tags, `OP_15 CMSV + 3× CSV` hub, and star gates. For `tags-79-h256-turbo` (`d = [58, 59×5, 58, 59×2]`), Lean proves the unconditional all-18-key peeling bound **`α < 2^-78.854`** (`tags79H256Turbo_forgery_script`, only `0.140` bits of overhead vs `2^-78.994` matched!). For `tags-87-h256` (`d = [58, 59×5, 58, 59, 58]`), Lean proves **`α < 2^-86.843`** unconditional all-18-key (`tags87H256_forgery_87_script`, only `0.007` bits of cross-key overhead across all 17 other pubkeys vs **`α < 2^-86.850`** matched-key `tags87H256_forgery_87_matched_script`!). Both have wire-witness completeness (`tags79H256Turbo_complete_wire`, `tags87H256_complete_wire`).
- **Real bytes & real spends:** kernel-checked 286-byte body certificates (`TagH256Bytecode.tags79H256TurboBodyExpected`, `tagH256Body_d79_sha256`, `TagsH256Certificates.tags87H256BodyExpected`, `tagH256Body_d87_sha256`, `tags87H256TestBodyExpected`) matching `src/proven.rs` byte-for-byte, plus production spends (`proofs/pqsb-lean/scripts/tags79_h256_turbo_d79_spend.json`, `tags87_h256_d87_spend.json`) verified across Lean 4, Rust, and Bitcoin Core 26.0 (4,964 differential cases, 0 disagreements).
- **Native 256-bit `HashChain` two-level & fresh-nonce unforgeability:** `Introspection.Script.TwoLevel.TagsH256` instantiates `Malleable.HashChain` directly on native `BitVec 256` (`hashChainBaseBound256 84`) with zero 160-bit truncation, proving `unforgeable_twoLevel_tags79h256turbo_bitcoin_B20` / `_concrete_B20` (`B = 2^20`, `C = 1117/1000 < 0.160 b`), `unforgeable_twoLevel_tags87h256_bitcoin_B28` / `_concrete_B28` (`B = 2^28`, `C = 1117/1000 < 0.160 b`), and fresh-nonce counterparts.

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
- **2×:** the 32-byte salt stays fixed for an epoch (`2^20` tries for `tags-79-h256-turbo`; `2^24` tries for `tags-80-v2`; `2^28` tries for `tags-87-h256`, `tags-87`, `tags-80`, and `pins-80`). Each try changes only the locktime instead, set to `rank XOR mask`, where the mask is a secret derived per epoch from the search seed. The locktime sits at the very end of the message, so the phone saves the hash state for everything before it and redoes only the last block. Each try costs about half as much.
- **Finality:** the input's sequence is final (`0xffffffff`), so the locktime never delays the spend. The mask keeps the locktime from revealing how many tries were made.

**Speed, compared with the old Standard lock signing Normal:**

| Lock + signing | Relative time to sign (vs `pins-80` + Normal) |
|---|---|
| Standard (`pins-80`) + Normal | 1× |
| Standard (`pins-80`) + 2× | 0.47× |
| Standard+ (`tags-87` / `tags-87-h256`) + 2× | ~0.35× (~0.75× tries vs `pins-80`, 4-compression aligned 2×) |
| SegWit v1 (`tags-80`) + Normal | 0.054× |
| SegWit v1 (`tags-80`) + 2× | 0.029× (~35× faster) |
| SegWit v2 (`tags-80-v2`) + 2× | ~0.0066× (~4.4× fewer tries than `tags-80` + 2×, ~150× faster than `pins-80` + Normal) |
| **Turbo Zero-RIPEMD (`tags-79-h256-turbo`) + 2×** | **~0.0017× (~3.8× fewer tries than `tags-80-v2` + 2×, ~580× faster than `pins-80` + Normal)** |

Changing the salt every `2^20`, `2^24`, or `2^28` tries instead of `2^32` costs nothing measurable (85.4 vs 85.0 M tries/s on CPU).

**What's proved** (`proofs/introspection-lean/Introspection/Script/TwoLevel/`, headline theorems `unforgeable_twoLevel_tags79h256turbo_bitcoin_B20`, `unforgeable_twoLevel_tags87h256_bitcoin_B28`, `unforgeable_twoLevel_tags80v2_bitcoin_B24`, `unforgeable_twoLevel_tags87_bitcoin_B28`, `unforgeable_twoLevel_tags80_bitcoin_B28`, and `unforgeable_twoLevel_pins80_bitcoin_B28`, with `unforgeable_fresh_*_bitcoin` and `*_concrete*` alongside):

- **Same footing as Normal:** inside the model, 2× has every term Normal has. The one exception is the term for the simulated release, which is multiplied by a factor that depends on the lock and the epoch size:

  | Lock | Shipping epoch | Proved upper bound (`p_valid`, bits) | Comparison epoch |
  |---|---|---|---|
  | `tags-79-h256-turbo` | `2^20` | `1.0772` (`< 0.108` bits) | `2^21`: `1.1582` (`< 0.212` b); `2^22`: `1.3314` (`< 0.413` b) |
  | `tags-87-h256` | `2^28` | `1.0772` (`< 0.108` bits) | `2^24`: `1.0048` (`< 0.007` bits) |
  | `tags-80-v2` | `2^24` | `1.2772` (`< 0.353` bits) | `2^28`: `8.179` (`< 3.032` bits) |
  | `tags-87` | `2^28` | `1.0772` (`< 0.108` bits) | `2^24`: `1.0048` (`< 0.007` bits) |
  | `tags-80` | `2^28` | `2.5264` (`< 1.338` bits) | `2^30`: `9.056` (`< 3.179` b); `2^32`: `36.22` (`< 5.179` b) |
  | `pins-80` | `2^28` | `1.04` (`< 0.055` bits) | `2^32`: `1.73` |

  This is why `tags-79-h256-turbo` uses `2^20`, `tags-80-v2` uses `2^24`, and the other SegWit locks use `2^28`. The forgery-density term doesn't change.
- **Real bytes:** the model uses the literal BIP-143 byte layout our signer hashes (`Layer2.lean`), and it is proved to encode payments unambiguously.
- **Hash model:** SHA-256 is one public random oracle, shared by key derivation and every BIP-143 hash, and Bitcoin's double hash is literally that oracle applied twice (`Sha256RO.lean`). The same model covers 2× and Normal. The cost of collisions between the two stages is charged explicitly, at about 2^-174 for the tabled budgets, and leaves the loss figures above unchanged.

## What's still assumed or open

These apply to Normal as much as to 2×, and they are not evidence of an attack:

1. **Model to code.** `ConcreteRefinement.lean` proves, for each lock and both signing modes, that a changed payment Bitcoin's witness check accepts gives a forgery in the model, with the same query budgets. That rests on two named assumptions, which are hypotheses and not proofs:
   - `BitcoinCoreConsensusObligation`: Core's script evaluation, commitments, `OP_HASH160`/`OP_RIPEMD160` (for the 160-bit locks) or `OP_HASH256`/`OP_SHA256` (for `tags-79-h256-turbo` and `tags-87-h256`) behave as modelled at the byte level.
   - `RustSignerKeygenObligation`: our Rust key generation and signer reproduce the model exactly, including every byte of the witness they disclose.
   Neither adds a hidden error term, but neither has a numerical bound yet either. Connecting a serialized P2WSH witness to the interpreter's stack is also part of applying the result.
2. **Key generation details.** Rust shuffles bucket assignments; for the 160-bit locks the witness carries 32-byte tags where Lean models 160 bits, whereas `TagsH256.lean` models the 256-bit `OP_HASH256`/`OP_SHA256` tags natively on `BitVec 256`. Any remaining encoding details fall under the Rust assumption above.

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
(cd proofs/pqsb-lean && lake env leanchecker -v PQSB.Script.Tag113Main && lake env leanchecker -v PQSB.Script.TagV2Main && lake env leanchecker -v PQSB.Script.Tag87Main && lake env leanchecker -v PQSB.Script.TagH256Main)
(cd proofs/introspection-lean && lake env leanchecker -v Introspection.Script.TwoLevel.Tags80 && lake env leanchecker -v Introspection.Script.TwoLevel.TagsV2 && lake env leanchecker -v Introspection.Script.TwoLevel.Tags87 && lake env leanchecker -v Introspection.Script.TwoLevel.TagsH256)

# Verify Rust's TAGS80_BODY, TAGS80V2_BODY, TAGS87_BODY, TAGS79_H256_TURBO_BODY, and TAGS87_H256_BODY match Lean's certificates byte for byte:
PQSB_LEAN_DIR=proofs/pqsb-lean cargo test --locked --test proven -- --ignored
```

There is no `sorry`, `axiom` or `native_decide` anywhere in the `PQSB` or `Introspection` proof libraries, and `#print axioms` on the headline theorems shows only `propext`, `Classical.choice` and `Quot.sound`.

Rust implementation and conformance checks: [`src/tags.rs`](src/tags.rs), [`src/tags_v2.rs`](src/tags_v2.rs), [`src/tags_87.rs`](src/tags_87.rs), [`src/tags_h256.rs`](src/tags_h256.rs), [`src/proven.rs`](src/proven.rs), [`src/lean_count.rs`](src/lean_count.rs), and [`tests/proven.rs`](tests/proven.rs).
