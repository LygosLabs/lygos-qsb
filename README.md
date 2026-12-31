# lygos-qsb

Lygos's production implementation of **Practical Quantum Safe Bitcoin (PQSB)** vault locks and their machine-checked **Lean 4** proofs.

This repository is the canonical public home for the PQSB locks shipped in Lygos Quantum Vaults—pairing the pure-Rust `lygos-qsb` library, cross-platform GPU search shaders, and formal Lean 4 proofs in one repository so CI verifies byte-for-byte conformance between the shipped Rust scripts and Lean's kernel certificates.

For standalone, independent (including air-gapped) vault recovery from a 12- or 24-word seed phrase, see [`LygosLabs/pqsb-recover`](https://github.com/LygosLabs/pqsb-recover).

---

## Shipped Locks & Signing Modes

| Lock ID | App label | Script type | Openings / Reveal | Modeled in-flight forgery work (classical / idealized Grover) |
|---|---|---|---|---|
| `tags-79-h256-turbo` | Turbo Zero-RIPEMD (SegWit) | Single-bank P2WSH (`N = 84`, `h = 9`, `c = 5` deferred tags, `OP_15` multisig, `OP_HASH256` + `OP_SHA256`, **zero RIPEMD-160**, `3,111 B`) | `μ = 1` arrangement | `~2^79` (`2^-78.854` unconditional all-18-key / `2^-78.994` matched) / `~2^39.5` (`~2^124.8` Grover at rest) |
| `tags-87-h256` | Standard+ Zero-RIPEMD (SegWit) | Single-bank P2WSH (`N = 84`, `h = 9`, `c = 5` deferred tags, `OP_15` multisig, `OP_HASH256` + `OP_SHA256`, **zero RIPEMD-160**, `3,111 B`) | `μ = 1` arrangement | `~2^87` matched (`2^-86.994`; `2^-82.183` unconditional all-18-key peeling) / `~2^41`–`2^43.5` (`~2^124.8` Grover at rest) |
| `tags-80-v2` | Standard v2 (SegWit) | Dual-bank P2WSH (`N = 114`/bank: `73` shared + `41` private, `h = 8`, `c = 4` deferred tags, `3,592 B`) | `μ = 1` canonical bank | `~2^80` (`2^-79.725` unconditional all-16-key / `2^-79.999` matched) / `~2^40` |
| `tags-87` | Standard+ (SegWit) | Single-bank P2WSH (`N = 84`, `h = 9`, `c = 5` deferred tags, `OP_15` multisig, `2,103 B`) | `μ = 1` arrangement | `~2^87` matched (`2^-86.994`; `2^-82.183` unconditional all-18-key peeling) / `~2^41`–`2^43.5` |
| `tags-80` | Standard v1 (SegWit) | P2WSH (`N = 113`, 8 positions, 3 tags) | `μ = 1` arrangement | `~2^80` (`2^-79.999`) / `~2^40` |
| `pins-80` | Standard (earlier SegWit) | P2WSH (`N = 79`, 9 positions, 4 pins) | `μ = 120` | `~2^80` (`2^-80.09`) / `~2^40` |
| `legacy-124` | Enhanced (bare legacy) | Bare multisig-style script (`K = 206`) | 4 components | `~2^124` / `~2^62` |

*Legacy compatibility note:* `LockKind::Mpins80Dev` and `SpendMode::FreshAligned` remain exported solely for backwards compatibility with earlier internal test/recovery fixtures; they are retired and never used for new vaults.

*Before a spend is broadcast, none of a vault's hash commitments have revealed openings on-chain; the modeled figures above apply to forging a competing transaction once an honest spend is in flight (modeled estimates, not a promise). See [`LYGOS-PROOFS.md`](LYGOS-PROOFS.md) for the exact proved bounds, epoch factors, and named assumptions.*

- **Two-level (2×) signing & Star topology:** Fixes a 32-byte salt per epoch (`2^20` tries for `tags-79-h256-turbo`, `2^24` tries for `tags-80-v2`, `2^28` tries for `tags-87-h256`, `tags-87`, `tags-80`, and `pins-80`) and iterates masked `nLockTime` (with final sequence `0xffffffff`), saving the BIP-143 midstate and hashing only the final SHA-256 block per try. For all Star locks (`tags-79-h256-turbo`, `tags-87-h256`, `tags-80-v2`, `tags-87`), TV7 search adds an 18-bit Stage-1 filter, bucketed top-32 Stage-2 index, ARMv8 SHA-2, and x86-64 SHA-NI 2× acceleration (`src/fast_x86.rs`).
- **Pre-funding script verification ([`src/proven.rs`](src/proven.rs)):** Independently rebuilds every SegWit vault script (`tags-79-h256-turbo`, `tags-87-h256`, `tags-80-v2`, `tags-87`, `tags-80`, `pins-80`) from Lean's certified bytecode layout before funding and rejects any single-byte mismatch.
- **Pre-release disclosure gate ([`src/lean_count.rs`](src/lean_count.rs), [`src/gate.rs`](src/gate.rs), [`src/interp.rs`](src/interp.rs)):** Independently checks exact arrangement count (`= 1`), verifies star-topology disclosure and dual-bank selector binding, and validates the candidate witness against a pure-Rust Bitcoin Script consensus interpreter (cross-checked differentially against Bitcoin Core 26.0 `libbitcoinconsensus`).
- **GPU shaders (TV7):** Apple Metal ([`metal/search.metal`](metal/search.metal)) and Vulkan 1.1 compute ([`vulkan/search.comp`](vulkan/search.comp)) kernels matching [`src/gpu.rs`](src/gpu.rs) (`TABLE_VERSION = 7`, covering `tags-79-h256-turbo`, `tags-87-h256`, `tags-80-v2`, `tags-87`, `tags-80`, `pins-80`, and `legacy-124`).

---

## Repository Layout

```text
.
├── src/                        # Pure-Rust `lygos-qsb` crate (native + wasm32)
├── tests/                      # Differential, consensus, vector, wipe, and Lean conformance tests
├── examples/                   # CPU search benchmark (`cargo run --release --example bench`)
├── metal/search.metal          # Apple Metal GPU search kernel
├── vulkan/search.comp          # Vulkan 1.1 compute shader (Linux / Windows / Android)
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
lygos-qsb = { git = "https://github.com/LygosLabs/lygos-qsb", tag = "v0.3.1" }
```

For `wasm32-unknown-unknown` builds (derivation, lock assembly, script verification, and search-job encoding without host threads):

```toml
[dependencies]
lygos-qsb = { git = "https://github.com/LygosLabs/lygos-qsb", tag = "v0.3.1", default-features = false }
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
