# Lygos: pure-SHA-256 PQSB locks and 2× signing, with their Lean 4 proofs

This repository pairs Lygos's production `lygos-qsb` Rust implementation with machine-checked Lean 4.36.0 proofs for Lygos's `v0.5.0` pure-SHA-256 locks (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`, `legacy-124-h256`), frozen v1 SegWit locks (`tags-80`, `pins-80`), and two-level (`2×`) signing:

1. **The locks:**
   - **`tags-79-h256-turbo`** (`N = 91`, 9 gates, 4 tags, `W1a` schedule `P2ad | F21a | J4i | F1 | POP×2`, `μ ≤ 1`, `OP_15` CMSV, `OP_HASH256` + `OP_SHA256`, **0 RIPEMD-160 / 0 SHA-1**, `3,345 B / 201 ops`): Turbo pure-SHA-256 lock eliminating 160-bit commitments (`~124.75 b` multi-target Grover at rest) while signing in `~8.6M` expected tries.
   - **`tags-85-h256`** (`N = 91`, 9 gates, 4 tags, `W2-Opt9` schedule `F1 | P2ad | F21a | P2ad | F1 | POP×3`, `μ ≤ 4`, `D = [58, 59×5, 58, 59, 58]`, `OP_15` CMSV, `OP_HASH256` + `OP_SHA256`, **0 RIPEMD-160 / 0 SHA-1**, `3,345 B / 201 ops`): Fast Standard+ pure-SHA-256 lock eliminating `J4` (`P(valid): 55.2% → 83.9%`) to sign in `~929M` expected tries (~`2.4×` faster than `tags-87-h256`) at **`2^-84.843` unconditional all-18-key** (`2^-84.999` RO-averaged).
   - **`tags-87-h256`** (`N = 91`, 9 gates, 4 tags, `W1a` schedule, `μ ≤ 1`, `D = [58, 59×5, 58, 59, 58]`, `OP_15` CMSV, `OP_HASH256` + `OP_SHA256`, **0 RIPEMD-160 / 0 SHA-1**, `3,345 B / 201 ops`): Standard+ pure-SHA-256 lock closing the cross-key peeling gap to **`2^-86.843` unconditional all-18-key** (`2^-86.999` RO-averaged, `2^-86.850` matched) with exact Dual-52 alignment (`D_6 = 244 B / D_9 = 180 B`).
   - **`legacy-124-h256`** (`K = 166`, `N = [17, 18, 19, 19]`, `t = [4, 4, 4]`, `d = [56, 56, 56, 56]`, `9,997 B / 199 ops`, `OP_SHA256` + `OP_HASH256`, **0 RIPEMD-160 / 0 SHA-1**): Bare pure-SHA-256 legacy lock achieving `~124 b` in-flight soundness and `2^124.05` bare at-rest Grover security.
   - **`tags-80`** (`N = 113`, 8 positions, 3 tags) & **`pins-80`** (`N = 79`, 9 positions, 4 pins): Frozen SegWit v1 locks.
2. **The signing search:** "two-level" (`2×`), fixing a 32-byte salt per epoch (`2^20` tries for `tags-79-h256-turbo`, `2^28` tries for `tags-85-h256`, `tags-87-h256`, `tags-80`, and `pins-80`) and iterating masked `nLockTime` so each try hashes only the final BIP-143 SHA-256 block.

## The SegWit locks (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`, `tags-80`, `pins-80`)

A quantum vault is spent by grinding: the device tries transactions until one hashes into a pattern the lock script accepts. The lock commits to hidden openings. A winning spend reveals a small subset of them, and the script checks that they line up in an allowed arrangement. Someone who can break ECDSA, with a quantum computer or otherwise, still has to make the lock accept *their* transaction without knowing the hidden openings. The honest signer knows the openings, so its search is far shorter.

| | `pins-80` | `tags-80` | `tags-79-h256-turbo` | `tags-85-h256` | `tags-87-h256` |
|---|---|---|---|---|---|
| Opening / tag hash | `HASH160` / `RIPEMD160` | `HASH160` / `RIPEMD160` | **`HASH256` / `SHA256` (pure SHA-256)** | **`HASH256` / `SHA256` (pure SHA-256)** | **`HASH256` / `SHA256` (pure SHA-256)** |
| Committed openings | 79 | 113 | **91 (`W1a`, `μ ≤ 1`)** | **91 (`W2-Opt9`, `μ ≤ 4`)** | **91 (`W1a`, `μ ≤ 1`)** |
| What a spend reveals | 9 pos, 4 pins | 8 pos, 3 tags | 9 gates, 4 tags (`52` payload / `53` wire) | 9 gates, 4 tags (`52` payload / `53` wire) | 9 gates, 4 tags (`52` payload / `53` wire) |
| Average tries to spend | `2^31.79` | `2^27.46` | **`2^23.04` (~8.6M)** | **`2^29.79` (~929M)** | **`2^31.04` (~2.21B)** |
| Forgery bound (classical) | `2^-80.09` | `2^-79.999` | **`2^-78.999` RO** (`2^-78.854` worst) | **`2^-84.999` RO** (`2^-84.843` worst) | **`2^-86.999` RO** (`2^-86.843` worst) |
| Two-level epoch (`p_valid`) | `2^28` (`< 0.055` b) | `2^28` (`< 1.338` b) | **`2^20` (`< 0.186` b) / `2^21` (`< 0.363` b)** | **`2^28` (`< 0.279` b) / `2^24` (`< 0.019` b)** | **`2^28` (`< 0.186` b) / `2^24` (`< 0.012` b)** |

**What's proved for `tags-79-h256-turbo`, `tags-85-h256`, and `tags-87-h256`** (`proofs/pqsb-lean/PQSB/MultiPins91.lean`, `TwoLevelParams.lean`, `Script/TagsH256Certificates.lean`, `Script/TagH256*.lean`, and `proofs/introspection-lean/Introspection/Script/TwoLevel/TagsH256.lean`):

- **Zero RIPEMD-160 / zero SHA-1 & exact bytecode:** `tagH256_noRipemd`, `tagH256Script_d79_cert`, `tagH256Script_d85_cert`, and `tagH256Script_d87_cert` prove all three `3,345 B ≤ 3,600 B`, `201 ≤ 201` consensus ops scripts parse cleanly with zero `OP_RIPEMD160` (`0xa6`), zero `OP_SHA1` (`0xa7`), and zero `OP_HASH160` (`0xa9`) opcodes, Dual-52 `D_6 = 244 B` / `D_9 = 180 B` alignment (`tagH256_d6_d9_alignment`), zero DER dead-zone hits in `[64..=73]`, and `m = 5` tag-stack isolation (`tagH256_fixed_tag_roll_never_touches_pool`).
- **Tight unconditional all-18-key soundness & completeness (both `W1a` and `W2-Opt9`):** `tagH256_accept_extract` extracts all 9 32-byte `OP_HASH256` openings, 4 32-byte `OP_SHA256` tags, `OP_15 CMSV + 3× CSV` hub, and star gates for both `TagH256Schedule.w1a` and `.w2Opt9`.
  - `tags-79-h256-turbo` (`W1a`, `μ ≤ 1`): **`α < 2^-78.854`** unconditional all-18-key (`tags79H256Turbo_forgery_script`), **`< 2^-78.9994`** RO-averaged (`tags79H256Turbo_forgery_ro_script`), wire completeness (`tags79H256Turbo_complete_wire`).
  - `tags-85-h256` (`W2-Opt9`, `μ ≤ 4`): **`α < 2^-84.843`** unconditional all-18-key (`tags85H256_forgery_85_script`), **`< 2^-84.9993`** RO-averaged (`tags85H256_forgery_85_ro_script`), **`< 2^-84.850`** matched (`tags85H256_forgery_85_matched_script`), wire completeness (`tags85H256_complete_wire`).
  - `tags-87-h256` (`W1a`, `μ ≤ 1`): **`α < 2^-86.843`** unconditional all-18-key (`tags87H256_forgery_87_script`), **`< 2^-86.9993`** RO-averaged (`tags87H256_forgery_87_ro_script`), **`< 2^-86.850`** matched (`tags87H256_forgery_87_matched_script`), wire completeness (`tags87H256_complete_wire`).
- **Real bytes & real spends:** kernel-checked 289-byte body certificates (`TagH256Bytecode.tags79H256TurboBodyExpected`, `TagsH256Certificates.tags85H256BodyExpected`, `tags87H256BodyExpected`, `tags85H256TestBodyExpected`, `tags87H256TestBodyExpected`) and SHA-256 digests (`tagH256Body_d79_sha256`, `tagH256Body_d85_sha256`, `tagH256Body_d87_sha256`) matching `src/proven.rs` byte-for-byte, plus production spends (`proofs/pqsb-lean/scripts/tags79_h256_turbo_d79_spend.json`, `tags85_h256_d85_spend.json`, `tags87_h256_d87_spend.json`) verified across Lean 4, Rust, and Bitcoin Core 26.0 (7,112 differential cases, 0 disagreements).
- **Native 256-bit `HashChain` two-level & fresh-nonce unforgeability:** `Introspection.Script.TwoLevel.TagsH256` instantiates `Malleable.HashChain` directly on native `BitVec 256` (`N = 91, t = 13`, `hashChainBaseBound256 91`) with zero 160-bit truncation, proving `unforgeable_twoLevel_tags79h256turbo_{bitcoin,concrete}_B20`, `unforgeable_twoLevel_tags85h256_{bitcoin,concrete}_B28`, `unforgeable_twoLevel_tags87h256_{bitcoin,concrete}_B28`, RO-averaged (`*_ro_*`), and fresh-nonce (`unforgeable_fresh_*_concrete`) theorems for all three locks.

**What's proved for `legacy-124-h256`** (`proofs/pqsb-lean/PQSB/LegacyH256.lean`):

- **Resource & pure-SHA-256 bytecode certificate:** `legacyH256Script_cert` certifies the exact `9,997 B ≤ 10,000 B` bare `scriptPubKey`, `199 ≤ 201` consensus ops, `57` scriptSig items, `1,794 B` spend, `10,008 B` funding, `239` 32-byte commitments (`73` scalar + `166` auxiliary), peak stack `459 ≤ 1,000`, and zero `OP_RIPEMD160`/`OP_SHA1`/`OP_HASH160` opcodes.
- **In-flight & bare at-rest soundness:** `legacyH256_inflight_soundness` connects `d = [56, 56, 56, 56]` directly to the `~124`-bit classical forgery bound (`legacy_target_124`), and `legacyH256_grover_at_rest_124` certifies `239 · (2^124)^2 < 2^256` (`~124.05 b` bare at-rest multi-target Grover).

**What's proved for `tags-80`** (`proofs/pqsb-lean/PQSB/Script/Tag113*.lean`, headline theorems in `Tag113Main.lean`, such as `tags80_forgery_80_script` and `tags80_complete_wire`):

- **Soundness & completeness:** any witness the script accepts reveals a real arrangement of the committed openings (`2^-79.999` forgery bound), and every honest spend is accepted.
- **Real bytes & real spend:** kernel-checked certificates match `src/proven.rs::TAGS80_BODY`, and `proofs/pqsb-lean/scripts/tags80_d80_spend.json` passes 3-way differential conformance (4,311 cases, 0 disagreements).

**What the app does with it:**

- **Before funding:** the phone rebuilds each SegWit vault's script from the Lean byte layout, independently of our script builder. It refuses to fund if the two differ by a single byte.
- **Before releasing a spend:** an independent counter checks the arrangement multiplicity (`= 1` for `tags-80`, `tags-79-h256-turbo`, and `tags-87-h256`; `≤ 4` for `tags-85-h256`), and the consensus interpreter verifies the full witness before broadcast.

## 2× signing (`two-level`)

Each try changes something in the transaction and re-hashes the BIP-143 signature message.

- **Normal:** each try puts a fresh random 32-byte nonce in an `OP_RETURN` output. That changes the outputs hash, so every try redoes the outputs hash and the final message.
- **2×:** the 32-byte salt stays fixed for an epoch (`2^20` tries for `tags-79-h256-turbo`; `2^28` tries for `tags-85-h256`, `tags-87-h256`, `tags-80`, and `pins-80`). Each try changes only the locktime instead, set to `rank XOR mask`, where the mask is a secret derived per epoch from the search seed. The locktime sits at the very end of the message, so the phone saves the hash state for everything before it and redoes only the last block.
- **Finality:** the input's sequence is final (`0xffffffff`), so the locktime never delays the spend. The mask keeps the locktime from revealing how many tries were made.

**What's proved** (`proofs/introspection-lean/Introspection/Script/TwoLevel/`, headline theorems `unforgeable_twoLevel_tags79h256turbo_bitcoin_B20`, `unforgeable_twoLevel_tags85h256_bitcoin_B28`, `unforgeable_twoLevel_tags87h256_bitcoin_B28`, `unforgeable_twoLevel_tags80_bitcoin_B28`, and `unforgeable_twoLevel_pins80_bitcoin_B28`, with `unforgeable_fresh_*_bitcoin` and `*_concrete*` alongside):

- **Same footing as Normal:** inside the model, 2× has every term Normal has. The one exception is the term for the simulated release, which is multiplied by a factor that depends on the lock and the epoch size:

  | Lock | Shipping epoch | Proved upper bound (`p_valid`, bits) | Comparison epoch |
  |---|---|---|---|
  | `tags-79-h256-turbo` (`W1a`) | `2^20` | `1.1372` (`< 0.186` bits) | `2^21`: `1.2858` (`< 0.363` b); `2^22`: `1.6161` (`< 0.693` b) |
  | `tags-85-h256` (`W2-Opt9`) | `2^28` | `1.2133` (`< 0.279` bits) | `2^24`: `1.0126` (`< 0.019` bits) |
  | `tags-87-h256` (`W1a`) | `2^28` | `1.1372` (`< 0.186` bits) | `2^24`: `1.0083` (`< 0.012` bits) |
  | `tags-80` | `2^28` | `2.5264` (`< 1.338` bits) | `2^30`: `9.056` (`< 3.179` b); `2^32`: `36.22` (`< 5.179` b) |
  | `pins-80` | `2^28` | `1.0385` (`< 0.055` bits) | `2^32`: `1.729` (`< 0.790` bits) |

  This is why `tags-79-h256-turbo` uses `2^20` and `tags-85-h256`, `tags-87-h256`, `tags-80`, and `pins-80` use `2^28`. The forgery-density term doesn't change.
- **Real bytes:** the model uses the literal BIP-143 byte layout our signer hashes (`Layer2.lean`), and it is proved to encode payments unambiguously.
- **Hash model:** SHA-256 is one public random oracle, shared by key derivation and every BIP-143 hash, and Bitcoin's double hash is literally that oracle applied twice (`Sha256RO.lean`). The same model covers 2× and Normal. The cost of collisions between the two stages is charged explicitly and leaves the loss figures above unchanged.

## What's still assumed or open

These apply to Normal as much as to 2×, and they are not evidence of an attack:

1. **Model to code.** `ConcreteRefinement.lean` proves, for each lock and both signing modes, that a changed payment Bitcoin's witness check accepts gives a forgery in the model, with the same query budgets. That rests on two named assumptions, which are hypotheses and not proofs:
   - `BitcoinCoreConsensusObligation`: Core's script evaluation, commitments, `OP_HASH160`/`OP_RIPEMD160` (for the 160-bit locks) or `OP_HASH256`/`OP_SHA256` (for `tags-79-h256-turbo`, `tags-85-h256`, and `tags-87-h256`) behave as modelled at the byte level.
   - `RustSignerKeygenObligation`: our Rust key generation and signer reproduce the model exactly, including every byte of the witness they disclose.
   Neither adds a hidden error term, but neither has a numerical bound yet either. Connecting a serialized P2WSH witness to the interpreter's stack is also part of applying the result.
2. **Key generation details.** Rust shuffles bucket assignments; for the 160-bit locks the witness carries 32-byte tags where Lean models 160 bits, whereas `TagsH256.lean` models the 256-bit `OP_HASH256`/`OP_SHA256` tags natively on `BitVec 256`. Any remaining encoding details fall under the Rust assumption above.

## Checking it yourself

Lean 4.36.0, with the same mathlib for both projects.

```sh
cd proofs/pqsb-lean && lake exe cache get && LEAN_NUM_THREADS=4 lake build && LEAN_NUM_THREADS=4 lake build pqsb-script-check
cd ../introspection-lean && lake exe cache get && LEAN_NUM_THREADS=4 lake build
# Whole-library axiom audit across PQSB and Introspection:
cd ../.. && bash proofs/audit_axioms.sh
# Kernel re-check, one module at a time:
ulimit -s 65536
(cd proofs/pqsb-lean && \
  lake env leanchecker -v PQSB.LegacyH256 && \
  lake env leanchecker -v PQSB.MultiPins91 && \
  lake env leanchecker -v PQSB.Script.Tag113Certificates && \
  lake env leanchecker -v PQSB.Script.Tag113Main && \
  lake env leanchecker -v PQSB.Script.TagsH256Certificates && \
  lake env leanchecker -v PQSB.Script.TagH256Bytecode && \
  lake env leanchecker -v PQSB.Script.TagH256Main)
(cd proofs/introspection-lean && \
  lake env leanchecker -v Introspection.Script.TwoLevel.Tags80 && \
  lake env leanchecker -v Introspection.Script.TwoLevel.Pins80 && \
  lake env leanchecker -v Introspection.Script.TwoLevel.TagsH256)

# Verify Rust's TAGS80_BODY, TAGS79_H256_TURBO_BODY, TAGS85_H256_BODY, and TAGS87_H256_BODY match Lean's certificates byte for byte:
PQSB_LEAN_DIR=proofs/pqsb-lean cargo test --locked --test proven -- --ignored
```

There is no `sorry`, `axiom` or `native_decide` anywhere in the `PQSB` or `Introspection` proof libraries, and `#print axioms` on the headline theorems shows only `propext`, `Classical.choice` and `Quot.sound`.

Rust implementation and conformance checks: [`src/tags.rs`](src/tags.rs), [`src/tags_h256.rs`](src/tags_h256.rs), [`src/legacy_h256.rs`](src/legacy_h256.rs), [`src/truc.rs`](src/truc.rs), [`src/proven.rs`](src/proven.rs), [`src/lean_count.rs`](src/lean_count.rs), and [`tests/proven.rs`](tests/proven.rs).
