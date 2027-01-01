# lygos-qsb

Lygos's production implementation of **Practical Quantum Safe Bitcoin (PQSB)** vault locks and their machine-checked **Lean 4** proofs.

This repository is the canonical public home for the PQSB locks shipped in Lygos Quantum Vaults—pairing the pure-Rust `lygos-qsb` library, cross-platform GPU search shaders, and formal Lean 4 proofs in one repository so CI verifies byte-for-byte conformance between the shipped Rust scripts and Lean's kernel certificates.

For standalone, independent (including air-gapped) vault recovery from a 12- or 24-word seed phrase, see [`LygosLabs/pqsb-recover`](https://github.com/LygosLabs/pqsb-recover).

---

## Shipped Locks: Security, Sizing & Benchmarks

| Lock ID | App label | Hash / Layout | Script bytes / ops | Spend vsize (1-in 1-out) | Expected tries | At-rest Grover (P2WSH / disclosed pool) | In-flight forgery work (classical / idealized Grover) | Two-level epoch (`C_K` loss) |
|---|---|---|---:|---:|---:|---|---|---|
| `tags-79-h256-turbo` | Turbo Zero-RIPEMD | `OP_HASH256` + `OP_SHA256`, **zero RIPEMD-160** (`N = 84`, `h = 9`, `c = 5`, `OP_15` CMSV) | `3,111 B` / `201` | `1,394 vB` | `~10.9M` (`2^23.37`) | `~2^128` / `~2^124.8` | `2^-78.999` RO all-18-key (`2^-78.854` worst-case) / `~2^39.5` | `2^20` (`< 0.108 b`) / `2^21` (`< 0.212 b`) |
| `tags-87-h256` | Standard+ Zero-RIPEMD | `OP_HASH256` + `OP_SHA256`, **zero RIPEMD-160** (`N = 84`, `h = 9`, `c = 5`, `OP_15` CMSV, balanced `3×58`) | `3,111 B` / `201` | `1,394 vB` | `~2.77B` (`2^31.37`) | `~2^128` / `~2^124.8` | `2^-86.999` RO all-18-key (`2^-86.843` worst-case) / `~2^43.5` | `2^28` (`< 0.108 b`) |
| `tags-80-v2` | Standard v2 | `OP_HASH160` + `OP_RIPEMD160`, dual-bank (`73` shared + `41`/bank, `h = 8`, `c = 4`, `OP_12` CMSV) | `3,592 B` / `201` | `1,459 vB` | `~41.6M` (`2^25.31`) | `~2^128` / `~2^76.4` | `2^-79.9988` RO all-16-key (`2^-79.725` worst-case) / `~2^40` | `2^24` (`< 0.353 b`) |
| `tags-87` | Standard+ | `OP_HASH160` + `OP_RIPEMD160`, single-bank (`N = 84`, `h = 9`, `c = 5`, `OP_15` CMSV) | `2,103 B` / `201` | `1,142 vB` | `~2.77B` (`2^31.37`) | `~2^128` / `~2^76.8` | `2^-86.854` RO all-18-key (`2^-82.183` worst-case) / `~2^43.4` | `2^28` (`< 0.108 b`) |
| `tags-80` | Standard v1 | `OP_HASH160` + `OP_RIPEMD160`, single-bank (`N = 113`, `h = 8`, `c = 3` tags) | `2,686 B` / `201` | `1,223 vB` | `~184M` (`2^27.46`) | `~2^128` / `~2^76.6` | `2^-79.999` / `~2^40` | `2^28` (`< 1.338 b`) |
| `pins-80` | Standard (earlier) | `OP_HASH160` + `OP_RIPEMD160`, single-bank (`N = 79`, `h = 9`, `c = 4` pins, `μ ≤ 120`) | `1,985 B` / `201` | `1,104 vB` | `~3.71B` (`2^31.79`) | `~2^128` / `~2^76.8` | `2^-80.09` / `~2^40` | `2^28` (`< 0.055 b`) |
| `legacy-124` | Enhanced (bare legacy) | `OP_SHA1`, 4-component bare script (`K = 206`, nonstandard funding `scriptPubKey`) | `9,987 B` / `199` | `1,795 vB` | `~2^28` nonce + `3×~2^26` sub | `~2^76` *(bare script)* | `~2^124` / `~2^62` | `fresh` only |

*Legacy compatibility note:* `LockKind::Mpins80Dev` and `SpendMode::FreshAligned` remain exported solely for backwards compatibility with earlier internal test/recovery fixtures; they are retired and never used for new vaults.

*Notes on sizing & security:*
- **Consensus ops** include `OP_CHECKMULTISIG[VERIFY]` pubkey counts (`186 + 15 = 201` for `tags-79-h256-turbo`, `tags-87-h256`, and `tags-87`; `189 + 12 = 201` for `tags-80-v2`; `181 + 18 = 199` for `legacy-124`). **Spend vsize** is the worst-case bound (`LockKind::spend_vsize_bound_as`) for 1 vault input paying 1 P2WPKH output plus the 34-byte `OP_RETURN` nonce output (`legacy-124` carries its `9,987 B` bare script in the funding transaction, not the spend).
- **At rest vs. in flight:** Before a SegWit vault is spent, only its 32-byte `SHA-256` P2WSH script hash is on-chain (`~2^128` idealized Grover); even if a vault's `witnessScript` is disclosed beforehand, `tags-79-h256-turbo` and `tags-87-h256` eliminate 160-bit `OP_HASH160`/`OP_RIPEMD160` commitments completely (`~2^124.8` multi-target Grover over `N = 84` 256-bit `OP_HASH256` commitments). In-flight figures bound forging a competing spend once an honest spend is broadcast (modeled estimates, not a promise). See [`QUANTUM-SECURITY.md`](QUANTUM-SECURITY.md) for physical parallel-Grover / NIST `MAXDEPTH` cost modeling in Bitcoin's 10-minute confirmation window, and [`LYGOS-PROOFS.md`](LYGOS-PROOFS.md) for the exact Lean 4 theorems, epoch factors, and named assumptions.

### Measured CPU Benchmarks & Estimated iPhone Spend Times

CPU throughput and spend times are **measured** with `examples/bench.rs` on an **AMD Ryzen 9 5950X** (16 cores / 32 threads, x86-64 `SHA-NI` backend, release profile, uncontended). The right-hand column adds **modeled estimates** for an **iPhone 16 Pro (Apple A18 Pro)** running `two-level` signing (ARMv8 SHA-2 CPU alone vs. CPU + Apple Metal GPU).

| Lock ID | 5950X `fresh` | 5950X `two-level` | `two-level` speedup | 5950X measured spend (32T CPU, search + sign + gate) | Est. iPhone 16 Pro (A18 Pro, `two-level` mean: CPU+Metal / CPU-only)* |
|---|---:|---:|---:|---|---|
| `tags-79-h256-turbo` | `42.1 M/s` | **`221.6 M/s`** | `5.3×` | **p50 `0.07 s`**, p95 `0.17 s` *(10 spends)* | **`< 0.1 s`** (`~0.14 s` CPU-only) |
| `tags-80-v2` | `40.6 M/s` | **`228.8 M/s`** | `5.6×` | **p50 `0.12 s`**, p95 `0.50 s` *(10 spends)* | **`~0.2–0.3 s`** (`~0.5 s` CPU-only) |
| `tags-80` | `35.3 M/s` | **`194.8 M/s`** | `5.5×` | **p50 `0.76 s`**, p95 `1.39 s` *(5 spends)* | **`~1.4–1.7 s`** (`~3.1 s` CPU-only) |
| `tags-87-h256` | `40.2 M/s` | **`218.9 M/s`** | `5.4×` | `~12.7 s` mean / `~8.8 s` median *(expected)* | **`~15–18 s`** (`~35 s` CPU-only; `~11–13 s` median) |
| `tags-87` | `40.7 M/s` | **`232.1 M/s`** | `5.7×` | `~11.9 s` mean / `~8.3 s` median *(expected)* | **`~15–18 s`** (`~35 s` CPU-only; `~11–13 s` median) |
| `pins-80` | `36.2 M/s` | **`167.8 M/s`** | `4.6×` | `~22.1 s` mean / `~15.3 s` median *(expected)* | **`~31–37 s`** (`~67 s` CPU-only; `~21–26 s` median) |
| `legacy-124` | `52.4` / `31.0 M/s` | — | — | **p50 `15.84 s`**, p95 `22.92 s` *(3 `fresh` spends)* | **`~12–16 s`** *(`fresh` only; nonstandard bare script)* |

*\*Modeled iPhone 16 Pro (A18 Pro) estimates (not device-benchmarked here), assuming `~150–180 M tries/s` combined ARMv8 SHA-2 + Metal `lqsb_pins_epoch_dual52` (`~80 M/s` CPU-only) for Dual-52 Star locks (`tags-79-h256-turbo`, `tags-87-h256`, `tags-80-v2`, `tags-87`), `~100–130 M tries/s` (`~55–60 M/s` CPU-only) for non-Dual-52 SegWit locks (`tags-80`, `pins-80`), and `~30–40 M tries/s` for `legacy-124` (`fresh`). Actual on-device times vary with thermal state, background load, and exponential search variance (`median ≈ 0.69× mean`).*

Reproduce every size, rate, and end-to-end spend timing locally:

```sh
cargo run --locked --release --example bench -- sizes
cargo run --locked --release --example bench -- rates
cargo run --locked --release --example bench -- tags-79-h256-turbo 10 0 0 two-level
cargo run --locked --release --example bench -- tags-80-v2 10 0 0 two-level
cargo run --locked --release --example bench -- tags-80 5 0 0 two-level
cargo run --locked --release --example bench -- legacy-124 3 0 0 fresh
```

### Architecture Highlights

- **Two-level (2×) signing & Dual-52 Star topology:** Fixes a 32-byte salt per epoch (`2^20` tries for `tags-79-h256-turbo`, `2^24` tries for `tags-80-v2`, `2^28` tries for `tags-87-h256`, `tags-87`, `tags-80`, and `pins-80`) and iterates masked `nLockTime` (with final sequence `0xffffffff`), saving the BIP-143 midstate and hashing only the final SHA-256 block per try. All four Star locks (`tags-79-h256-turbo`, `tags-87-h256`, `tags-80-v2`, `tags-87`) hit exact Dual-52 alignment (`q = 11, r = 0, nb = 1` on both tight gate and Hub), accelerating search with L1-hot Stage-1 filtering, 512-bucket Stage-2 + Gate-1 early reject, Dual-52 x86-64 SHA-NI (`src/fast_x86.rs`), and 4-lane Dual-52 ARMv8 SHA-2 NEON (`src/fast_arm.rs`).
- **Pre-funding script verification ([`src/proven.rs`](src/proven.rs)):** Independently rebuilds every SegWit vault script (`tags-79-h256-turbo`, `tags-87-h256`, `tags-80-v2`, `tags-87`, `tags-80`, `pins-80`) from Lean's certified bytecode layout before funding and rejects any single-byte mismatch.
- **Pre-release disclosure gate ([`src/lean_count.rs`](src/lean_count.rs), [`src/gate.rs`](src/gate.rs), [`src/interp.rs`](src/interp.rs)):** Independently checks exact arrangement count (`= 1`), verifies star-topology disclosure and dual-bank selector binding, and validates the candidate witness against a pure-Rust Bitcoin Script consensus interpreter (cross-checked differentially against Bitcoin Core 26.0 `libbitcoinconsensus`).
- **GPU shaders (TV7-compatible Dual-52 + IMAD 2-pass compaction):** Apple Metal ([`metal/search.metal`](metal/search.metal)) and Vulkan 1.1 compute ([`vulkan/search.comp`](vulkan/search.comp)) kernels matching [`src/gpu.rs`](src/gpu.rs) (`TABLE_VERSION = 7`, covering all 7 shipped locks) with workgroup/threadgroup Stage-1 stream compaction, 256-byte shared Dual-52 templates, Round-63 pruning, optional Ampere/Ada `IMAD` dual-issue (`FC_IMAD_DUALISSUE`) + 2-pass cold split (`FC_PASS_MODE`, `~2.06–2.08 GH/s` on RTX 3080), zero-spill VEX SHA-NI (`src/fast_x86.rs`), and 4-lane ARMv8 SHA-2 NEON across all grinders (`src/fast_arm.rs`).

---

## Repository Layout

```text
.
├── src/                        # Pure-Rust `lygos-qsb` crate (native + wasm32)
├── tests/                      # Differential, consensus, vector, wipe, and Lean conformance tests
├── examples/                   # CPU search benchmark (`cargo run --release --example bench`)
├── metal/search.metal          # Apple Metal GPU search kernel
├── vulkan/search.comp          # Vulkan 1.1 compute shader (Linux / Windows / Android)
├── QUANTUM-SECURITY.md         # Physical quantum cost model (Zalka / NIST MAXDEPTH)
├── LYGOS-PROOFS.md             # Plain-language overview of Lygos's SegWit & two-level Lean proofs
└── proofs/
    ├── pqsb-lean/              # Lean 4.36 script soundness, completeness, counting & byte certificates
    └── introspection-lean/     # Lean 4.36 two-level & fresh-nonce random-oracle unforgeability proofs
```

---

## Using `lygos-qsb` from Rust

Add a pinned release tag to `Cargo.toml`:

```toml
[dependencies]
lygos-qsb = { git = "https://github.com/LygosLabs/lygos-qsb", tag = "v0.4.1" }
```

For `wasm32-unknown-unknown` builds (derivation, lock assembly, script verification, and search-job encoding without host threads):

```toml
[dependencies]
lygos-qsb = { git = "https://github.com/LygosLabs/lygos-qsb", tag = "v0.4.1", default-features = false }
```

---

## Verifying Everything Locally

### 1. Rust tests, clippy, and byte-for-byte Lean conformance

```sh
cargo test --locked
cargo clippy --lib -- -D warnings
cargo check --target wasm32-unknown-unknown --no-default-features

# Verify `src/proven.rs` lock bodies (`TAGS80_BODY`, `TAGS80V2_BODY`, `TAGS87_BODY`, `TAGS79_H256_TURBO_BODY`, `TAGS87_H256_BODY`) match Lean's certificates byte for byte:
PQSB_LEAN_DIR=proofs/pqsb-lean cargo test --locked --test proven -- --ignored
```

### 2. Machine-checked Lean 4 proofs

Requires [elan](https://github.com/leanprover/elan) (auto-selects `leanprover/lean4:v4.36.0` from `lean-toolchain`):

```sh
# Script soundness, completeness, counting, and byte certificates
cd proofs/pqsb-lean
lake exe cache get
LEAN_NUM_THREADS=4 lake build
LEAN_NUM_THREADS=4 lake build pqsb-script-check

# Two-level (2×) and fresh-nonce random-oracle unforgeability proofs
cd ../introspection-lean
lake exe cache get
LEAN_NUM_THREADS=4 lake build

# Audit all PQSB and Introspection declarations for zero sorry / custom axioms
cd ../..
bash proofs/audit_axioms.sh

# Standalone kernel replay on headline modules
ulimit -s 65536
(cd proofs/pqsb-lean && \
  lake env leanchecker -v PQSB.Script.Tag113Certificates && \
  lake env leanchecker -v PQSB.Script.Tag113Main && \
  lake env leanchecker -v PQSB.Script.TagV2Certificates && \
  lake env leanchecker -v PQSB.Script.TagV2Main && \
  lake env leanchecker -v PQSB.Script.Tag87Certificates && \
  lake env leanchecker -v PQSB.Script.Tag87Main && \
  lake env leanchecker -v PQSB.Script.TagsH256Certificates && \
  lake env leanchecker -v PQSB.Script.TagH256Bytecode && \
  lake env leanchecker -v PQSB.Script.TagH256Main)
(cd proofs/introspection-lean && \
  lake env leanchecker -v Introspection.Script.TwoLevel.Tags80 && \
  lake env leanchecker -v Introspection.Script.TwoLevel.Pins80 && \
  lake env leanchecker -v Introspection.Script.TwoLevel.TagsV2 && \
  lake env leanchecker -v Introspection.Script.TwoLevel.Tags87 && \
  lake env leanchecker -v Introspection.Script.TwoLevel.TagsH256)
```

### 3. 3-way differential spend conformance (Lean 4 ↔ Rust ↔ Bitcoin Core)

After building `proofs/pqsb-lean` (including the `pqsb-script-check` executable) and `proofs/pqsb-lean/scripts/tags80-bridge`:

```sh
cargo build --locked --manifest-path proofs/pqsb-lean/scripts/tags80-bridge/Cargo.toml --release
python3 proofs/pqsb-lean/scripts/tags80_crosscheck.py
python3 proofs/pqsb-lean/scripts/tags_v2_87_crosscheck.py
python3 proofs/pqsb-lean/scripts/tags_h256_crosscheck.py
```

---

## Attribution & License

Released under the [MIT License](LICENSE).

Ported from and built on top of Espresso Systems' MIT-licensed PQSB reference implementation and Lean 4 formalizations ([`EspressoSystems/PQSB`](https://github.com/EspressoSystems/PQSB)). This repository includes only MIT-licensed code and proof files; Espresso's separate LaTeX/PDF paper and explorer components are not included.
