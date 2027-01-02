# lygos-qsb

Lygos's production implementation of **Practical Quantum Safe Bitcoin (PQSB)** vault locks and their machine-checked **Lean 4** proofs.

This repository is the canonical public home for the PQSB locks shipped in Lygos Quantum Vaults—pairing the pure-Rust `lygos-qsb` library (including Blind Outsourced GPU v2 grinding), the `lygos-qsb-multisig` post-quantum Bitcoin multisig crate, cross-platform GPU search shaders, BIP-431 TRUC v3 + BIP-433 P2A CPFP fee-bumping helpers, and formal Lean 4 proofs in one repository so CI verifies byte-for-byte conformance between the shipped Rust scripts and Lean's kernel certificates.

For standalone, independent (including air-gapped) vault recovery from a 12- or 24-word seed phrase, see [`LygosLabs/pqsb-recover`](https://github.com/LygosLabs/pqsb-recover).

---

## Shipped Locks: Security, Sizing & Benchmarks

| Lock ID | App label | Hash / Layout | Script bytes / ops | Spend vsize (1-in 1-out) | Expected tries | At-rest Grover (P2WSH / disclosed pool) | In-flight forgery work (classical / idealized Grover) | Two-level epoch (`C_K` loss) |
|---|---|---|---:|---:|---:|---|---|---|
| `tags-79-h256-turbo` | Turbo Pure-SHA-256 | `OP_HASH256` + `OP_SHA256`, **0 RIPEMD / 0 SHA-1** (`N = 91`, `h = 9`, `g = 4`, `W1a`, `μ ≤ 1`, `OP_15` CMSV) | `3,345 B` / `201` | `1,445 vB` | `~8.6M` (`2^23.04`) | `~2^128` / `~2^124.75` | `2^-78.999` RO all-18-key (`2^-78.854` worst-case) / `~2^39.5` | `2^20` (`< 0.186 b`) / `2^21` (`< 0.363 b`) |
| `tags-85-h256` | Standard+ Fast Pure-SHA-256 | `OP_HASH256` + `OP_SHA256`, **0 RIPEMD / 0 SHA-1** (`N = 91`, `h = 9`, `g = 4`, `W2-Opt9`, `μ ≤ 4`, `OP_15` CMSV) | `3,345 B` / `201` | `1,444 vB` | `~929M` (`2^29.79`) | `~2^128` / `~2^124.75` | `2^-84.999` RO all-18-key (`2^-84.843` worst-case) / `~2^42.5` | `2^28` (`< 0.279 b`) / `2^24` (`< 0.019 b`) |
| `tags-87-h256` | Standard+ Pure-SHA-256 | `OP_HASH256` + `OP_SHA256`, **0 RIPEMD / 0 SHA-1** (`N = 91`, `h = 9`, `g = 4`, `W1a`, `μ ≤ 1`, `OP_15` CMSV) | `3,345 B` / `201` | `1,444 vB` | `~2.21B` (`2^31.04`) | `~2^128` / `~2^124.75` | `2^-86.999` RO all-18-key (`2^-86.843` worst-case) / `~2^43.5` | `2^28` (`< 0.186 b`) / `2^24` (`< 0.012 b`) |
| `tags-80` | Standard v1 | `OP_HASH160` + `OP_RIPEMD160`, single-bank (`N = 113`, `h = 8`, `c = 3` tags, `μ = 1`) | `2,686 B` / `201` | `1,223 vB` | `~184M` (`2^27.46`) | `~2^128` / `~2^76.59` | `2^-79.999` / `~2^40` | `2^28` (`< 1.338 b`) |
| `pins-80` | Standard (earlier) | `OP_HASH160` + `OP_RIPEMD160`, single-bank (`N = 79`, `h = 9`, `c = 4` pins, `μ ≤ 120`) | `1,985 B` / `201` | `1,104 vB` | `~3.71B` (`2^31.79`) | `~2^128` / `~2^76.85` | `2^-80.09` / `~2^40` | `2^28` (`< 0.055 b`) |
| `legacy-124-h256` | Enhanced Pure-SHA-256 (bare) | `OP_SHA256` + `OP_HASH256`, **0 RIPEMD / 0 SHA-1**, 4-component bare script (`K = 166`, `N = [17,18,19,19]`) | `9,997 B` / `199` | `1,794 vB` | `~2^28` nonce + `3×~2^26` sub | `~2^124.05` *(bare script)* | `~2^124` / `~2^62` | `fresh` only |
| `legacy-124` | Enhanced v1 (bare legacy) | `OP_SHA1` + `OP_HASH160`, 4-component bare script (`K = 206`, nonstandard funding `scriptPubKey`) | `9,987 B` / `199` | `1,795 vB` | `~2^28` nonce + `3×~2^26` sub | `~2^76.8` *(bare script)* | `~2^124` / `~2^62` | `fresh` only |

*Legacy compatibility note:* `LockKind::Mpins80Dev` and `SpendMode::FreshAligned` remain exported solely for backwards compatibility with earlier internal test/recovery fixtures; they are retired and never used for new vaults.

*Notes on sizing & security:*
- **Consensus ops** include `OP_CHECKMULTISIG[VERIFY]` pubkey counts (`186 + 15 = 201` for `tags-79-h256-turbo`, `tags-85-h256`, and `tags-87-h256`; `201` for `tags-80` and `pins-80`; `181 + 18 = 199` for `legacy-124-h256` and `legacy-124`). **Spend vsize** is the worst-case bound (`LockKind::spend_vsize_bound_as`) for 1 vault input paying 1 P2WPKH output plus the 34-byte `OP_RETURN` nonce output (`legacy-124` and `legacy-124-h256` carry their bare scripts in the funding transaction, not the spend).
- **At rest vs. in flight:** Before a SegWit vault is spent, only its 32-byte `SHA-256` P2WSH script hash is on-chain (`~2^128` idealized Grover); even if a vault's `witnessScript` is disclosed beforehand, all three `v0.5.0` SegWit locks (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`) eliminate 160-bit `OP_HASH160`/`OP_RIPEMD160`/`OP_SHA1` commitments completely (`~2^124.75` multi-target Grover over `N = 91` 256-bit `OP_HASH256` commitments), and `legacy-124-h256` achieves `~2^124.05` bare at-rest Grover across all `239` 256-bit commitments. In-flight figures bound forging a competing spend once an honest spend is broadcast (modeled estimates, not a promise). See [`QUANTUM-SECURITY.md`](QUANTUM-SECURITY.md) for physical parallel-Grover / NIST `MAXDEPTH` cost modeling in Bitcoin's 10-minute confirmation window, and [`LYGOS-PROOFS.md`](LYGOS-PROOFS.md) for the exact Lean 4 theorems, epoch factors, and named assumptions.

### Measured CPU Benchmarks & Estimated iPhone Spend Times

CPU throughput is **measured** with `examples/bench.rs` on an **AMD Ryzen 9 5950X** (16 cores / 32 threads, x86-64 `SHA-NI` backend, release profile, uncontended). The right-hand column adds **modeled estimates** for an **iPhone 16 Pro (Apple A18 Pro)** running `two-level` signing (ARMv8 SHA-2 CPU alone vs. CPU + Apple Metal GPU).

| Lock ID | 5950X `fresh` | 5950X `two-level` | `two-level` speedup | 5950X expected mean / median spend (32T CPU) | Est. iPhone 16 Pro (A18 Pro, `two-level` mean: CPU+Metal / CPU-only)* |
|---|---:|---:|---:|---|---|
| `tags-79-h256-turbo` | `61.6 M/s` | **`333.2 M/s`** | `5.4×` | **`~0.03 s` mean** / `~0.02 s` median | **`< 0.06 s`** (`~0.11 s` CPU-only) |
| `tags-80` | `53.4 M/s` | **`293.0 M/s`** | `5.5×` | `~0.63 s` mean / `~0.44 s` median | **`~1.4–1.7 s`** (`~3.1 s` CPU-only) |
| `tags-85-h256` | `61.4 M/s` | **`334.8 M/s`** | `5.5×` | **`~2.8 s` mean** / `~1.9 s` median | **`~5–6 s`** (`~12 s` CPU-only; `~3.5–4.2 s` median) |
| `tags-87-h256` | `61.1 M/s` | **`334.1 M/s`** | `5.5×` | `~6.6 s` mean / `~4.6 s` median | **`~12–15 s`** (`~28 s` CPU-only; `~8–10 s` median) |
| `pins-80` | `51.5 M/s` | **`257.4 M/s`** | `5.0×` | `~14.4 s` mean / `~10.0 s` median | **`~31–37 s`** (`~67 s` CPU-only; `~21–26 s` median) |
| `legacy-124-h256` | `69.1` / `69.3 M/s` | — | — | `~6–7 s` mean *(`fresh` only)* | **`~10–13 s`** *(`fresh` only; bare script)* |
| `legacy-124` | `80.2` / `44.8 M/s` | — | — | `~7–9 s` mean *(`fresh` only)* | **`~12–16 s`** *(`fresh` only; bare script)* |

*\*Modeled iPhone 16 Pro (A18 Pro) estimates (not device-benchmarked here), assuming `~150–180 M tries/s` combined ARMv8 SHA-2 + Metal 2-pass Dual-52 kernels (`~80 M/s` CPU-only) for Dual-52 Star locks (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`), `~100–130 M tries/s` (`~55–60 M/s` CPU-only) for non-Dual-52 SegWit locks (`tags-80`, `pins-80`), and `~30–40 M tries/s` for legacy locks (`fresh`). Actual on-device times vary with thermal state, background load, and exponential search variance (`median ≈ 0.69× mean`).*

Reproduce every size, rate, and end-to-end spend timing locally:

```sh
cargo run --locked --release --example bench -- sizes
cargo run --locked --release --example bench -- rates
cargo run --locked --release --example bench -- tags-79-h256-turbo 10 0 0 two-level
cargo run --locked --release --example bench -- tags-85-h256 3 0 0 two-level
cargo run --locked --release --example bench -- tags-80 5 0 0 two-level
cargo run --locked --release --example bench -- legacy-124-h256 3 0 0 fresh
```

### Architecture Highlights

- **Unified pure-SHA-256 `N = 91, g = 4` engine (`W1a` & `W2-Opt9`):** All three `v0.5.0` SegWit locks (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`) share the same `3,345 B / 201 ops` single-bank `OP_HASH256` + `OP_SHA256` Star architecture with `m = 5` tag-stack margin, zero `[64..=73]` DER dead-zone hits, and exact Dual-52 alignment (`D_6 = 244 B / D_9 = 180 B`, both `mod 64 = 52`). `W2-Opt9` (`F1 | P2ad | F21a | P2ad | F1 | POP×3`) eliminates `J4` (`P(valid): 55.2% → 83.9%`) at `mu_cap = 4` for `tags-85-h256` (`~929M` expected tries, `~2.4×` faster than `tags-87-h256`).
- **Two-level (`2×`) signing:** Fixes a 32-byte salt per epoch (`2^20` tries for `tags-79-h256-turbo`, `2^28` tries for `tags-85-h256`, `tags-87-h256`, `tags-80`, and `pins-80`) and iterates masked `nLockTime` (with final sequence `0xffffffff`), saving the BIP-143 midstate and hashing only the final SHA-256 block per try.
- **BIP-431 TRUC v3 + BIP-433 P2A CPFP ([`src/truc.rs`](src/truc.rs)):** Wasm32-compatible helper module for building TRUC v3 (`nVersion = 3`) vault spends with a 240-sat Pay-to-Anchor (`OP_1 0x4e73`) ephemeral output for mempool-pinning-resistant CPFP fee bumping, enforcing strict `SIGHASH_ALL (0x01)` and refusing `0x81`.
- **Pre-funding script verification ([`src/proven.rs`](src/proven.rs)):** Independently rebuilds every SegWit vault script (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`, `tags-80`, `pins-80`) from Lean's certified bytecode layout before funding and rejects any single-byte mismatch.
- **Pre-release disclosure gate ([`src/lean_count.rs`](src/lean_count.rs), [`src/gate.rs`](src/gate.rs), [`src/interp.rs`](src/interp.rs)):** Independently checks exact arrangement count (`= 1` for `tags-80`, `tags-79-h256-turbo`, `tags-87-h256`; `≤ 4` for `tags-85-h256`), enforces pure-SHA-256 invariants, and validates the candidate witness against a pure-Rust Bitcoin Script consensus interpreter (cross-checked differentially against Bitcoin Core 26.0 `libbitcoinconsensus`).
- **Blind Outsourced GPU Grinding v2 ([`src/blind_grind.rs`](src/blind_grind.rs)):** Zero-trust, zero-custody grinding protocol (`hi20` / `hi24` / `hi32` truncated scalar prefixes + `Dual-8` zero-metadata alignment at `pad_bytes = 38`) enabling a mobile wallet to outsource SHA-256d grinding for `N = 91` pure-SHA-256 vaults without disclosing secret scalars, DER openings, `owner_sk`, `witnessScript`, or destination metadata, hardened with `B1`–`B4` validation caps.
- **Post-quantum Bitcoin multisig crate ([`crates/lygos-qsb-multisig`](crates/lygos-qsb-multisig/README.md)):** Zero-RIPEMD (`OP_HASH256` + `OP_SHA256`) multisig suite verified against Bitcoin Core 26.0, shipping `shamir-2of3` v2 (4-round rotated `3PC-GC` + `1-RT / 485 B` `hi36` 1-QR opening), institutional `shamir-3of5` (`10`-share `5PC` `BGIN19` RSS), and zero-wait `ImmSS-2of3` (hardened Dual-Execution `2PC-GC` + stateless SeedSigner wire protocol).
- **Upgraded GPU shaders (`TABLE_VERSION = 7`):**
  - **Vulkan 1.1 compute ([`vulkan/search.comp`](vulkan/search.comp)):** `GL_KHR_shader_subgroup_basic` + `GL_KHR_shader_subgroup_ballot` Stage-1/candidate compaction, specialization constants `FC_ROLL_PASS` (default 1), `FC_MOBILE_L1I`, `FC_SUBGROUP_BALLOT` (default 1), `FC_IMAD_DUALISSUE`, and `FC_PASS_MODE`, with `Q_CAP` specialized by `FC_SHM_MODE` and post-barrier Stage-2 + `atomicMax` overflow elimination.
  - **Apple Metal ([`metal/search.metal`](metal/search.metal)):** `simd_ballot` Stage-1/candidate compaction, rolled `2*todo` pass loop, and 2-pass indirect kernels (`lqsb_pins_epoch_dual52_pass1`, `lqsb_pins_epoch_dual52_pass1_shm16`, `lqsb_dual52_prep_indirect`, `lqsb_pins_epoch_dual52_pass2`).
  - **CPU backends:** Zero-spill VEX SHA-NI (`src/fast_x86.rs`) and 4-lane ARMv8 SHA-2 NEON (`src/fast_arm.rs`).

---

## Repository Layout

```text
.
├── src/                        # Pure-Rust `lygos-qsb` crate (native + wasm32; incl. `src/truc.rs`, `src/legacy_h256.rs`, `src/blind_grind.rs`)
├── crates/
│   └── lygos-qsb-multisig/     # Zero-RIPEMD PQSB multisig crate (`shamir-2of3` v2, `shamir-3of5`, `ImmSS-2of3`)
├── tests/                      # Differential, consensus, vector, wipe, and Lean conformance tests
├── examples/                   # CPU search benchmark (`cargo run --release --example bench`)
├── metal/search.metal          # Apple Metal GPU search kernel (2-pass Dual-52 + simd_ballot)
├── vulkan/search.comp          # Vulkan 1.1 compute shader (subgroupBallot + ROLL_PASS + 2-pass)
├── QUANTUM-SECURITY.md         # Physical quantum cost model (Zalka / NIST MAXDEPTH)
├── LYGOS-PROOFS.md             # Plain-language overview of Lygos's SegWit, legacy-h256 & two-level Lean proofs
└── proofs/
    ├── pqsb-lean/              # Lean 4.36 script soundness, completeness, counting & byte certificates
    └── introspection-lean/     # Lean 4.36 two-level & fresh-nonce random-oracle unforgeability proofs
```

---

## Using `lygos-qsb` from Rust

Add a pinned release tag to `Cargo.toml`:

```toml
[dependencies]
lygos-qsb = { git = "https://github.com/LygosLabs/lygos-qsb", tag = "v0.6.0" }
lygos-qsb-multisig = { git = "https://github.com/LygosLabs/lygos-qsb", tag = "v0.6.0" }
```

For `wasm32-unknown-unknown` builds (derivation, lock assembly, script verification, TRUC v3 + P2A, Blind Outsourced GPU v2, and search-job encoding without host threads):

```toml
[dependencies]
lygos-qsb = { git = "https://github.com/LygosLabs/lygos-qsb", tag = "v0.6.0", default-features = false }
```

---

## Verifying Everything Locally

### 1. Rust tests, clippy, and byte-for-byte Lean conformance

```sh
cargo test --workspace --locked
cargo test -p lygos-qsb-multisig --release --locked
cargo clippy --workspace --lib -- -D warnings
cargo check -p lygos-qsb --target wasm32-unknown-unknown --no-default-features

# Verify `src/proven.rs` lock bodies (`TAGS80_BODY`, `TAGS79_H256_TURBO_BODY`, `TAGS85_H256_BODY`, `TAGS87_H256_BODY`, plus test-length bodies and SHA-256 digests) match Lean's certificates byte for byte:
PQSB_LEAN_DIR=proofs/pqsb-lean cargo test -p lygos-qsb --locked --test proven -- --ignored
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
```

### 3. 3-way differential spend conformance (Lean 4 ↔ Rust ↔ Bitcoin Core)

After building `proofs/pqsb-lean` (including the `pqsb-script-check` executable) and `proofs/pqsb-lean/scripts/tags80-bridge`:

```sh
cargo build --locked --manifest-path proofs/pqsb-lean/scripts/tags80-bridge/Cargo.toml --release
python3 proofs/pqsb-lean/scripts/tags80_crosscheck.py
python3 proofs/pqsb-lean/scripts/tags_h256_crosscheck.py
```

---

## Attribution & License

Released under the [MIT License](LICENSE).

Ported from and built on top of Espresso Systems' MIT-licensed PQSB reference implementation and Lean 4 formalizations ([`EspressoSystems/PQSB`](https://github.com/EspressoSystems/PQSB)). This repository includes only MIT-licensed code and proof files; Espresso's separate LaTeX/PDF paper and explorer components are not included.
