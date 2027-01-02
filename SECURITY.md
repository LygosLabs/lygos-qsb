# Security Policy

## Scope of Formal Proofs

The Lean 4 formalizations in [`proofs/pqsb-lean`](proofs/pqsb-lean) and [`proofs/introspection-lean`](proofs/introspection-lean) compile with zero `sorry`, zero `native_decide`, and zero custom axioms (relying only on Lean's standard `propext`, `Classical.choice`, and `Quot.sound`).

As documented in [`LYGOS-PROOFS.md`](LYGOS-PROOFS.md), applying the theorems to Bitcoin mainnet rests on two explicitly named refinement obligations:

1. **`BitcoinCoreConsensusObligation`:** Bitcoin Core's consensus script evaluation, commitments, `OP_HASH160`/`OP_RIPEMD160` (for the frozen 160-bit locks) and `OP_HASH256`/`OP_SHA256` (for `tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`, and `legacy-124-h256`) match the modeled semantics at the byte level.
2. **`RustSignerKeygenObligation`:** The Rust derivation, search, and witness-assembly implementation in [`src/`](src/) faithfully implements the modeled key generation and single-disclosure discipline.

Runtime defenses in `lygos-qsb` shrink this trust gap by:
- Rebuilding every SegWit vault script from Lean's certified bytecode layout before funding ([`src/proven.rs`](src/proven.rs)) and verifying byte-for-byte parity in CI (`PQSB_LEAN_DIR=proofs/pqsb-lean cargo test --test proven -- --ignored`).
- Running an independent arrangement counter ([`src/lean_count.rs`](src/lean_count.rs)) and a pure-Rust consensus script interpreter ([`src/interp.rs`](src/interp.rs)) differentially tested against Bitcoin Core 26.0 (`libbitcoinconsensus`) before releasing any spend.
- Zeroizing secret key material, commitment preimages, and search jobs on drop (`zeroize`).

## Reporting a Vulnerability

Please report security issues privately to **security@lygos.finance** rather than opening a public GitHub issue.

Include a clear description of the issue, affected module or proof file, reproduction steps (or counterexample / Lean witness if applicable), and any relevant version or commit SHA.
