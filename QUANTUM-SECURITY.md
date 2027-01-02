# Physical Quantum Security Analysis (NIST `MAXDEPTH`, Zalka Parallel Grover & Soft-Fork Transition)

This document analyzes the **physical quantum resources** required to break Lygos's Practical Quantum Safe Bitcoin (PQSB) vault locks under a Cryptographically Relevant Quantum Computer (CRQC), explains why black-box Grover query counts (`~2^39.4`–`2^43.4`) cannot be equated to classical `2^40` operations inside a Bitcoin confirmation window, quantifies residual caveats honestly, and outlines the zero-stranding migration path to future Bitcoin post-quantum soft forks.

All algebraic and random-oracle forgery densities (`α`) cited here are machine-checked in Lean 4 (`proofs/pqsb-lean` and `proofs/introspection-lean`; see [`LYGOS-PROOFS.md`](LYGOS-PROOFS.md) and [`SECURITY.md`](SECURITY.md)).

---

## Executive Summary

Quoting PQSB's idealized black-box Grover query count (`~2^39.4` for `tags-79-h256-turbo`, `~2^42.4` for `tags-85-h256`, `~2^43.4` for `tags-87-h256`) as if it were classical work conflates abstract oracle queries with physical quantum time. Every single Grover iteration must reversibly compute and uncompute multiple BIP-143 double-SHA-256 circuits (`65,000+` T-depth each), and **Zalka's (1999) parallel Grover optimality theorem** proves that `S` parallel fault-tolerant quantum computers (FTQCs) yield only a `√S` depth reduction (`S = (R_need / R_max)^2`).

Under an aggressive `1 µs` logical gate time and the tightest published reversible SHA-256 circuit (**Lee et al., ICISC 2021**, `T-depth = 16,121`), forging a single in-flight spend inside a **10-minute (1-block) confirmation window** requires:

- **`tags-79-h256-turbo`** (`W1a`, `μ ≤ 1`, `α < 2^-78.854` worst-case / `< 2^-78.999` RO-averaged): **`9.9 × 10^15` (`2^53.1`) simultaneous FTQCs** totaling **`2.3 × 10^22` physical qubits** (`G-cost = 2^86.4`) — more than `10^15×` the hardware needed to break Bitcoin's secp256k1 ECDSA (`~10^6–10^7` physical qubits).
- **`tags-85-h256`** (`W2-Opt9`, `μ ≤ 4`, `α < 2^-84.843` worst-case / `< 2^-84.999` RO-averaged): **`6.3 × 10^17` (`2^59.1`) simultaneous FTQCs** totaling **`1.5 × 10^24` physical qubits** (`G-cost = 2^92.3`).
- **`tags-87-h256`** (`W1a`, `μ ≤ 1`, `α < 2^-86.843` worst-case / `< 2^-86.999` RO-averaged): **`2.5 × 10^18` (`2^61.1`) simultaneous FTQCs** totaling **`6.0 × 10^24` physical qubits** (`G-cost = 2^94.3`).
- **`legacy-124-h256`** (`α < 2^-123.999`, pure SHA-256 bare script): **`3.9 × 10^29` (`2^98.3`) simultaneous FTQCs** totaling **`9.1 × 10^35` physical qubits** (`G-cost = 2^131.5`), **and** `~2^124.05` bare at-rest multi-target Grover across all `239` 256-bit `OP_SHA256`/`OP_HASH256` commitments (eliminating `legacy-124`'s `~2^76.8` 160-bit bare-script exposure).

Even under a sci-fi **`10 ns` logical cycle time** combined with a **24-hour (144-block) mempool stall**, `tags-79-h256-turbo` still demands **`1.9 × 10^8` simultaneous FTQCs (`4.9 × 10^14` physical qubits)**, `tags-85-h256` demands **`1.2 × 10^10` simultaneous FTQCs (`3.1 × 10^16` physical qubits)**, and `tags-87-h256` demands **`4.8 × 10^10` simultaneous FTQCs (`1.3 × 10^17` physical qubits)**.

Meanwhile, **at rest**, SegWit P2WSH vaults reveal only a 32-byte `SHA-256` script hash on-chain (`~2^128` Grover). Even if a vault's `witnessScript` is disclosed before spending, all three `v0.5.0` pure-SHA-256 locks (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`) commit every pool entry with 256-bit `OP_HASH256` (`~2^124.75` multi-target Grover across `N = 91` commitments).

---

## 1. Adversary Model & Shipped Lock Parameters

### Strongest Post-Broadcast CRQC Adversary (Zero ECDLP Assumptions)

We grant the attacker a CRQC that breaks 256-bit secp256k1 ECDSA instantaneously (**Roetteler et al., ASIACRYPT 2017**: `2,330` logical qubits; **Litinski 2023**: `~50M` Toffoli gates):

1. **Before broadcast (at rest):** The adversary observes only the 32-byte P2WSH script hash on-chain (or, in the early-disclosure threat model, the `witnessScript` containing `N` hash commitments). Breaking ECDSA gives the adversary `owner_pk`'s secret key, which is insufficient without opening `h` distinct commitments (`8` or `9`) and `g` valid tags (`3` or `4`).
2. **After broadcast (in flight):** Once the honest spend enters the mempool, the adversary learns `witnessScript`, the `h` revealed openings `Sigma_0 .. Sigma_{h-1}` (each encoding a low-S ECDSA scalar `s_i` with trailing byte `0x01 = SIGHASH_ALL`), and the `g` revealed tags. Because the honest signer enforces exact disclosure multiplicity **`μ = 1`** (`W1a`: `tags-79-h256-turbo`, `tags-87-h256`, `tags-80`) or **`μ ≤ 4`** (`W2-Opt9`: `tags-85-h256`), at most `μ` valid commitment-to-gate assignments `(e_0 .. e_{h-1}, t_0 .. t_{g-1})` exist.
3. **Forgery goal:** Using the revealed scalars and arbitrary attacker-chosen ECDSA keys `(A_i, B_i)`, the adversary must find a conflicting transaction `tx*` redirecting funds to an attacker output whose BIP-143 sighash digests `(z_0 .. z_h)` simultaneously satisfy all `h` DER-length star-gate inequalities (`2(z_h - z_i) ≡ ±s_{e_i} ± t_i (mod q)` with `0 < t_i ≤ L_{d_i - 28}`, or any cross-key / non-`0x01` sighash path bounded unconditionally in Lean) **before the honest transaction confirms**.

### Certified Lock Parameters

| Lock Profile | Script / Ops | Pool & Hash Opcodes | Window Profile `D` | Lean Worst-Case `α` (All-Key) | Lean RO-Averaged `α` (All-Key) | Idealized Grover `√(1/α)` | At-Rest Multi-Target Grover (`√(2^n / M)`) |
|---|---|---|---|---|---|---|---|
| `tags-79-h256-turbo` | `3,345 B / 201` | `N=91, g=4` `W1a` `OP_HASH256` + `OP_SHA256` | `[58,59×5,58,59×2]` (`μ=1`) | `< 2^-78.854` | `< 2^-78.999` | `2^39.43` | `2^124.75` (`M=91`, 256-bit; behind P2WSH) |
| `tags-85-h256` | `3,345 B / 201` | `N=91, g=4` `W2-Opt9` `OP_HASH256` + `OP_SHA256` | `[58,59×5,58,59,58]` (`μ≤4`) | `< 2^-84.843` | `< 2^-84.999` | `2^42.42` | `2^124.75` (`M=91`, 256-bit; behind P2WSH) |
| `tags-87-h256` | `3,345 B / 201` | `N=91, g=4` `W1a` `OP_HASH256` + `OP_SHA256` | `[58,59×5,58,59,58]` (`μ=1`) | `< 2^-86.843` | `< 2^-86.999` | `2^43.42` | `2^124.75` (`M=91`, 256-bit; behind P2WSH) |
| `tags-80` | `2,686 B / 201` | `N=113, c=3` `HASH160` + `RIPEMD160` | `[56,59×7]` (`μ=1`) | `< 2^-79.999` *(matched)* | — | `2^40.00` | `2^76.59` (`M=113`, 160-bit; behind P2WSH) |
| `pins-80` | `1,985 B / 201` | `N=79, c=4` `HASH160` + `RIPEMD160` | `[55,58,59×7]` (`μ≤120`) | `< 2^-80.09` *(matched)* | — | `2^40.05` | `2^76.85` (`M=79`, 160-bit; behind P2WSH) |
| `legacy-124-h256` | `9,997 B / 199` | `73` `SHA256` + `166` `HASH256` (bare) | `[56,56,56,56]` | `< 2^-123.999` | — | `2^62.00` | **`2^124.05`** (`M=239`, 256-bit bare) |
| `legacy-124` | `9,987 B / 199` | `150` `SHA1` + `206` `HASH160` (bare) | `[56,56,56,56]` | `< 2^-123.999` | — | `2^62.00` | `~2^76.8` *(public on-chain at funding)* |

*(Note: The physical resource tables in Section 3 conservatively evaluate the worst-case fixed-`v ≠ 1` all-key Lean bounds `< 2^-78.854`, `< 2^-84.843`, `< 2^-86.843`, and `< 2^-123.999`. Using the tighter RO-averaged all-key bounds raises required FTQC counts by an additional `1.1–1.2×`.)*

---

## 2. Reversible BIP-143 Oracle Cost & Attacker-Optimal Quantum Circuit

### BIP-143 Preimage Structure & Nonce Regime Split

Each BIP-143 `SIGHASH_ALL` preimage has byte layout:

```text
nVersion(4) || hashPrevouts(32) || hashSequence(32) || outpoint(36) ||
varint(|scriptCode|) || scriptCode || amount(8) || nSequence(4) ||
hashOutputs(32) || nLockTime(4) || nHashType(4)
```

For `tags-79-h256-turbo`, `tags-85-h256`, and `tags-87-h256` (`3,345 B` `witnessScript`), the tightest gate `D_6` (`244 B`) and the star Hub `D_9` (`180 B`) are both **Dual-52 aligned** (`len mod 64 = 52`), so each requires only **1 inner + 1 outer = 2 SHA-256 compressions** from a precomputed midstate; other gates (`D_0, D_1, D_3, D_4, D_5, D_7, D_8`) span `2` inner blocks whenever `hashOutputs` varies (`D_0, D_1, D_5` span `2` inner blocks even with `hashOutputs` fixed).

Because 32-bit `nLockTime` is the **only** nonce field that avoids recomputing `hashOutputs` or `hashSequence` in superposition, the quantum oracle splits into two physical regimes at threshold `S_thresh = (1/α) / 2^32`:

- **Regime A (`S < (1/α) / 2^32` — `hashOutputs` varies in superposition):** Each FTQC searches `> 2^32` candidate transactions, so it must vary an output nonce (e.g., `OP_RETURN` bytes) inside the superposition. Computing `hashOutputs = SHA256d(outputs)` adds **2 sequential SHA-256 compressions** before `D_tight` and `D_hub` can start. With full reversible uncomputation (`O_f` must return all ancillas cleanly to `|0⟩`):
  - **T-depth per inner oracle call:** `2 (hashOutputs) + 2 (D_tight ∥ D_hub) + T_mod + 2 (uncompute D) + 2 (uncompute hashOutputs)` = **`8` sequential SHA-256 compressions + `T_mod` (`≈ 1,000` T-depth)** (`12` total compressions).
- **Regime B (`S ≥ (1/α) / 2^32` — `hashOutputs` fixed classically per FTQC; or `legacy-124[-h256]`):** When `S` is so large (`S ≥ 2^46.85` for `tags-79-h256-turbo`, `S ≥ 2^52.84` for `tags-85-h256`, `S ≥ 2^54.84` for `tags-87-h256`) that each FTQC explores `≤ 2^32` nonces, each machine fixes a distinct classical `hashOutputs` and superposes only 32-bit `nLockTime` (similarly, `legacy-124` and `legacy-124-h256` place outputs directly at the tail of the legacy sighash preimage):
  - **T-depth per inner oracle call:** `2 (D_tight ∥ D_hub) + T_mod + 2 (uncompute D)` = **`4` sequential SHA-256 compressions + `T_mod`** (`8` total compressions).

### Nested Amplitude Amplification Beats 10-Way Parallel Grover

Comparing the two oracle architectures shows **Nested Amplitude Amplification** (Cerf–Grover–Williams 2000; Brassard–Høyer–Mosca–Tapp 2002) strictly dominates single-level 10-way parallel Grover:

- **Nested AA (attacker-optimal baseline):** The inner oracle `O_{f_1}` evaluates only the Dual-52 tight gate + Hub (`p_1 = 2^-15` for `tags-79/85/87-h256`, `2^-31` for `legacy-124[-h256]`), while the outer oracle checks the remaining gates only at `1/√p_1`-suppressed frequency (`< 1%` overhead). Effective inner oracle calls are `R_need = (π²/8) √(1/α) ≈ 1.2337 √(1/α)`, with circuit width `Q_log = 2 · Q_sha + 1,024` (`+768` in Regime B).
- **Single-level 10-way parallel Grover:** Cuts iterations to `(π/4) √(1/α)`, but evaluating all 10 digests requires `10` (Regime A) or `6` (Regime B) sequential compressions and `10×` qubit width — costing **`10.6×` more physical qubits** and **`6.0×` higher `G-cost`** on `tags-79-h256-turbo` (10 min, `1 µs`).

### Reversible SHA-256 Circuit Parameters (Conservative in the Attacker's Favor)

- **Lee, Lee, Lee, Choi (ICISC 2021, LNCS 13218 / IET Inf. Sec. 2023):** Tightest published SHA-256 compression circuit: **`T-depth = 16,121`**, width **`799` logical qubits**, conservative `T-count ≈ 135,000` (`Q_log = 2,622` in Regime A, `2,366` in Regime B).
- **Amy, Di Matteo, Gheorghiu, Mosca, Parent, Schanck (SAC 2016, arXiv:1603.09383):** Widely cited benchmark SHA-256 circuit: **`T-depth = 70,400`**, **`T-count = 228,992`**, width **`2,402` logical qubits** (`Q_log = 5,828` in Regime A, `5,572` in Regime B).
- **Physical-to-logical ratio:** We assume **`1,000` physical qubits per logical qubit** (surface-code distance `d ≈ 21` at physical error rate `p_phys = 10^-3`, excluding magic-state distillation factories). Because per-machine space-time volumes here reach `10^12–10^16` logical qubit-cycles (requiring `d ≈ 27–37`, or `1,500–3,000+` physical/logical plus factories), all physical-qubit figures below are **conservative lower bounds by `2–5×`**.

---

## 3. Exact Zalka (1999) Parallel Grover & NIST `MAXDEPTH` Resource Tables

By **Zalka (Phys. Rev. A 60, 1999, quant-ph/9711070)**, Grover search is strictly optimal and cannot be parallelized better than partitioning the search space across `S` independent machines, yielding only a `√S` speedup in wall-clock depth:

$$R_{\max} = \frac{T_{\text{window}}}{T_{\text{depth,iter}} \cdot t_{\text{logical\_gate}}}, \qquad S = \max\!\left(1,\; \left(\frac{R_{\text{need}}}{R_{\max}}\right)^2\right), \qquad Q_{\text{phys}} = S \cdot Q_{\text{log}} \cdot 1000$$

$$G\text{-cost} = \sqrt{S}\, R_{\text{need}}\, C_{\text{iter}}, \qquad DW\text{-cost} = S \cdot (R_{\text{seq}}\, T_{\text{depth,iter}}) \cdot Q_{\text{log}}$$

*(In Regime B, `S` is floored at `S_thresh = (1/α) / 2^32` whenever `hashOutputs` is fixed classically per machine, with `R_seq = R_need / √S`.)*

### Table 3A — Physical Quantum Cost Across Shipped Locks (**Lee et al., ICISC 2021**, `T-depth = 16,121 / SHA-256`)

| Lock Profile (`α` worst-case all-key) | Window `T` | Logical Cycle | Regime | `R_need` | `R_max` | Simultaneous FTQCs `S` | **Total Physical Qubits** | Total `G-cost` | `DW-cost` |
|---|---|---|---|---|---|---|---|---|---|
| **`tags-79-h256-turbo`** (`2^-78.854`) | **10 min** (1 blk) | `10 µs` | B | `2^39.73` | `2^9.84` | `9.9 × 10^17` (`2^59.8`) | **`2.3 × 10^24`** (`2^81.0`) | `2^89.7` | `2^96.8` |
| | **10 min** (1 blk) | **`1 µs`** | B | `2^39.73` | `2^13.16` | **`9.9 × 10^15`** (`2^53.1`) | **`2.3 × 10^22`** (`2^74.3`) | **`2^86.4`** | **`2^93.5`** |
| | **10 min** (1 blk) | `10 ns` | A | `2^39.73` | `2^18.82` | `3.9 × 10^12` (`2^41.8`) | **`1.0 × 10^19`** (`2^63.2`) | `2^81.3` | `2^89.0` |
| | **1 hour** (6 blks) | `10 µs` | B | `2^39.73` | `2^12.42` | `2.8 × 10^16` (`2^54.6`) | **`6.5 × 10^22`** (`2^75.8`) | `2^87.1` | `2^94.2` |
| | **1 hour** (6 blks) | **`1 µs`** | B | `2^39.73` | `2^15.75` | **`2.8 × 10^14`** (`2^48.0`) | **`6.5 × 10^20`** (`2^69.1`) | **`2^83.8`** | **`2^90.9`** |
| | **1 hour** (6 blks) | `10 ns` | A | `2^39.73` | `2^21.40` | `1.1 × 10^11` (`2^36.7`) | **`2.8 × 10^17`** (`2^58.0`) | `2^78.7` | `2^86.4` |
| | **24 hours** (144 blks) | `10 µs` | B | `2^39.73` | `2^17.01` | `1.3 × 10^14` (`2^46.9`) | **`3.0 × 10^20`** (`2^68.0`) | `2^83.2` | `2^90.4` |
| | **24 hours** (144 blks) | **`1 µs`** | A | `2^39.73` | `2^19.34` | **`1.9 × 10^12`** (`2^40.8`) | **`4.9 × 10^18`** (`2^62.1`) | **`2^80.8`** | **`2^88.5`** |
| | **24 hours** (144 blks) | `10 ns` | A | `2^39.73` | `2^25.99` | `1.9 × 10^8` (`2^27.5`) | **`4.9 × 10^14`** (`2^48.8`) | `2^74.1` | `2^81.8` |
| **`tags-85-h256`** (`2^-84.843`) | **10 min** (1 blk) | `10 µs` | B | `2^42.72` | `2^9.84` | `6.3 × 10^19` (`2^65.8`) | **`1.5 × 10^26`** (`2^86.9`) | `2^95.7` | `2^102.8` |
| | **10 min** (1 blk) | **`1 µs`** | B | `2^42.72` | `2^13.16` | **`6.3 × 10^17`** (`2^59.1`) | **`1.5 × 10^24`** (`2^80.3`) | **`2^92.3`** | **`2^99.5`** |
| | **10 min** (1 blk) | `10 ns` | A | `2^42.72` | `2^18.82` | `2.5 × 10^14` (`2^47.8`) | **`6.5 × 10^20`** (`2^69.1`) | `2^87.3` | `2^95.0` |
| | **1 hour** (6 blks) | `10 µs` | B | `2^42.72` | `2^12.42` | `1.8 × 10^18` (`2^60.6`) | **`4.1 × 10^24`** (`2^81.8`) | `2^93.1` | `2^100.2` |
| | **1 hour** (6 blks) | **`1 µs`** | B | `2^42.72` | `2^15.75` | **`1.8 × 10^16`** (`2^54.0`) | **`4.1 × 10^22`** (`2^75.1`) | **`2^89.7`** | **`2^96.9`** |
| | **24 hours** (144 blks) | **`1 µs`** | A | `2^42.72` | `2^19.34` | **`1.2 × 10^14`** (`2^46.8`) | **`3.1 × 10^20`** (`2^68.1`) | **`2^86.7`** | **`2^94.5`** |
| | **24 hours** (144 blks) | `10 ns` | A | `2^42.72` | `2^25.99` | `1.2 × 10^10` (`2^33.5`) | **`3.1 × 10^16`** (`2^54.8`) | `2^80.1` | `2^87.8` |
| **`tags-87-h256`** (`2^-86.843`) | **10 min** (1 blk) | `10 µs` | B | `2^43.72` | `2^9.84` | `2.5 × 10^20` (`2^67.8`) | **`6.0 × 10^26`** (`2^88.9`) | `2^97.7` | `2^104.8` |
| | **10 min** (1 blk) | **`1 µs`** | B | `2^43.72` | `2^13.16` | **`2.5 × 10^18`** (`2^61.1`) | **`6.0 × 10^24`** (`2^82.3`) | **`2^94.3`** | **`2^101.5`** |
| | **10 min** (1 blk) | `10 ns` | A | `2^43.72` | `2^18.82` | `9.9 × 10^14` (`2^49.8`) | **`2.6 × 10^21`** (`2^71.1`) | `2^89.3` | `2^97.0` |
| | **1 hour** (6 blks) | `10 µs` | B | `2^43.72` | `2^12.42` | `7.0 × 10^18` (`2^62.6`) | **`1.7 × 10^25`** (`2^83.8`) | `2^95.1` | `2^102.2` |
| | **1 hour** (6 blks) | **`1 µs`** | B | `2^43.72` | `2^15.75` | **`7.0 × 10^16`** (`2^56.0`) | **`1.7 × 10^23`** (`2^77.1`) | **`2^91.8`** | **`2^98.9`** |
| | **1 hour** (6 blks) | `10 ns` | A | `2^43.72` | `2^21.40` | `2.8 × 10^13` (`2^44.7`) | **`7.2 × 10^19`** (`2^66.0`) | `2^86.7` | `2^94.4` |
| | **24 hours** (144 blks) | `10 µs` | B | `2^43.72` | `2^17.01` | `3.2 × 10^16` (`2^54.8`) | **`7.7 × 10^22`** (`2^76.0`) | `2^91.2` | `2^98.4` |
| | **24 hours** (144 blks) | **`1 µs`** | A | `2^43.72` | `2^19.34` | **`4.8 × 10^14`** (`2^48.8`) | **`1.3 × 10^21`** (`2^70.1`) | **`2^88.7`** | **`2^96.5`** |
| | **24 hours** (144 blks) | `10 ns` | A | `2^43.72` | `2^25.99` | `4.8 × 10^10` (`2^35.5`) | **`1.3 × 10^17`** (`2^56.8`) | `2^82.1` | `2^89.8` |
| **`legacy-124[-h256]`** (`2^-123.999`) | **10 min** (1 blk) | `10 µs` | L | `2^62.30` | `2^9.84` | `3.9 × 10^31` (`2^104.9`) | **`9.1 × 10^37`** (`2^126.1`) | `2^134.8` | `2^142.0` |
| | **10 min** (1 blk) | **`1 µs`** | L | `2^62.30` | `2^13.16` | **`3.9 × 10^29`** (`2^98.3`) | **`9.1 × 10^35`** (`2^119.5`) | **`2^131.5`** | **`2^138.7`** |
| | **1 hour** (6 blks) | **`1 µs`** | L | `2^62.30` | `2^15.75` | **`1.1 × 10^28`** (`2^93.1`) | **`2.5 × 10^34`** (`2^114.3`) | **`2^128.9`** | **`2^136.1`** |
| | **24 hours** (144 blks) | `10 ns` | L | `2^62.30` | `2^26.98` | `1.9 × 10^21` (`2^70.7`) | **`4.4 × 10^27`** (`2^91.8`) | `2^117.7` | `2^124.8` |

*(Notes for the frozen v1 SegWit locks: `tags-80` and `pins-80` sit `~1.1` bits above `tags-79-h256-turbo` in flight (`~2.2×` higher `S`), while retaining 160-bit `OP_HASH160`/`OP_RIPEMD160` commitments behind P2WSH.)*

### Table 3B — Sensitivity to Reversible SHA-256 Circuit Improvements

| Lock Profile | **Amy et al. (SAC 2016)** (`T-depth=70,400`, `10m / 1µs`) | **Lee et al. (ICISC 2021)** (`T-depth=16,121`, `10m / 1µs`) | **Hypothetical `4×` Below Lee** (`T-depth=4,000`, `10m / 10ns`) | **Hypothetical `4×` Below Lee** (`T-depth=4,000`, `24h / 10ns`) |
|---|---|---|---|---|
| `tags-79-h256-turbo` | `1.8×10^17` FTQCs / **`1.0×10^24` phys Q** (`G=2^89.2`) | `9.9×10^15` FTQCs / **`2.3×10^22` phys Q** (`G=2^86.4`) | `2.5×10^11` FTQCs / **`5.6×10^17` phys Q** | `1.2×10^7` FTQCs / **`2.7×10^13` phys Q** |
| `tags-85-h256` | `1.2×10^19` FTQCs / **`6.5×10^25` phys Q** (`G=2^95.2`) | `6.3×10^17` FTQCs / **`1.5×10^24` phys Q** (`G=2^92.3`) | `1.6×10^13` FTQCs / **`4.2×10^19` phys Q** | `7.7×10^8` FTQCs / **`2.0×10^15` phys Q** |
| `tags-87-h256` | `4.7×10^19` FTQCs / **`2.6×10^26` phys Q** (`G=2^97.2`) | `2.5×10^18` FTQCs / **`6.0×10^24` phys Q** (`G=2^94.3`) | `6.4×10^13` FTQCs / **`1.4×10^20` phys Q** | `3.1×10^9` FTQCs / **`6.9×10^15` phys Q** |

### Table 3C — Direct Mapping to NIST PQC `MAXDEPTH` Benchmarks

In NIST's post-quantum security evaluation (Jaques–Naehrig–Roetteler–Virdia, EUROCRYPT 2020), `MAXDEPTH = 2^40` corresponds to roughly **1 year** of continuous serial computation at `~30 ns` per logical gate. By contrast, a 10-minute Bitcoin confirmation window at `1 µs` logical gates enforces **`MAXDEPTH_mempool = 600 / 10^-6 = 6 × 10^8 ≈ 2^29.16`** — **`1,840×` shallower** than NIST's most aggressive `MAXDEPTH = 2^40`:

| Lock Profile | Mempool `10m / 1µs` (`MAXDEPTH ≈ 2^29.2`, Lee) | NIST `MAXDEPTH = 2^40` (Lee / Amy) | NIST `MAXDEPTH = 2^64` (Lee / Amy) |
|---|---|---|---|
| `tags-79-h256-turbo` | `S = 2^53.1`, **`G = 2^86.4`** | `S = 2^33.4 / 2^37.7`, `G = 2^77.1 / 2^80.0` | `S = 1`, `G = 2^60.4 / 2^61.1` *(multi-millennia serial)* |
| `tags-85-h256` | `S = 2^59.1`, **`G = 2^92.3`** | `S = 2^39.4 / 2^43.7`, `G = 2^83.1 / 2^85.9` | `S = 1`, `G = 2^63.4 / 2^64.1` |
| `tags-87-h256` | `S = 2^61.1`, **`G = 2^94.3`** | `S = 2^41.4 / 2^45.7`, `G = 2^85.1 / 2^88.0` | `S = 1`, `G = 2^64.4 / 2^65.1` |
| `legacy-124[-h256]` | `S = 2^98.3`, **`G = 2^131.5`** | `S = 2^76.6 / 2^80.8`, `G = 2^120.7 / 2^123.5` | `S = 2^28.6 / 2^32.8`, `G = 2^96.7 / 2^99.5` |

---

## 4. Why BHT `O(N^{1/3})` / CNS Quantum Collision Attacks Do Not Apply

A recurring question from reviewers is whether **Brassard–Høyer–Tapp (BHT 1997, `O(N^{1/3})`)** or **Chailloux–Naya-Plasencia–Schrottenloher (CNS, ASIACRYPT 2017)** quantum collision search reduces PQSB's `2^79`–`2^87` in-flight security to `2^27`–`2^29` queries. **It does not**, for three independent structural reasons in the Quantum Random Oracle Model (QROM):

1. **Single-transaction coupling eliminates meet-in-the-middle (`x = y`):** A collision algorithm requires two independent inputs `(x, y)` satisfying `f_1(x) = f_2(y)` (or `f(x) = f(y)` with `x ≠ y`). In PQSB, Bitcoin consensus evaluates all `h + 1` `OP_CHECKSIGVERIFY` sighash digests `(D_0 .. D_h)` on the **exact same spending transaction `tx`**, forcing `x = y`. Nor can differing `SIGHASH` flags decouple `D_i` from Hub `D_h`:
   - Every revealed opening `Sigma_i` has its trailing sighash byte `0x01 = SIGHASH_ALL` fixed inside its hash commitment (`OP_HASH256` / `OP_HASH160`), binding both `A_i` (at `D_i`) and `B_i` (at `D_h`) to the full `hashPrevouts || hashSequence || hashOutputs || nLockTime`.
   - Any non-`0x01` sighash byte `v ≠ 1` in the short signature `T_i` is verified identically at both `D_i` and `D_h` and is already accounted for in the unconditional all-key Lean density bound `α`.
   - Hence each candidate nonce `x` induces a fresh independent `(h + 1)`-tuple of BIP-143 digests whose acceptance indicator `F(x) ∈ {0, 1}` is i.i.d. `Bernoulli(α)`. By **BBBV (1997)** and **Zalka (1999)**, any `Q`-query QROM algorithm succeeds with probability at most `sin²((2Q + 1) arcsin √α) = O(Q² α)`, strictly enforcing **`Q = Ω(√(1/α))`**.
2. **`hashOutputs` collisions are strictly harder than direct forgery:** Finding a `SHA256d` collision `hashOutputs(tx_1) = hashOutputs(tx_2)` requires `O(2^{256/3}) = O(2^{85.3})` BHT queries (`~2^102–2^119` gate/memory cost under CNS / Jaques–Schanck 2019), vastly exceeding direct Grover forgery (`2^39.4–2^43.4`), and does not even break a fixed honest transaction (which is a **second-preimage** problem of cost `Ω(2^128)`).
3. **At-rest openings are fixed-target preimages, not collisions:** Against `M` fixed `n`-bit commitments (`M = 91` for `tags-*-h256`; `M = 239` for `legacy-124-h256`; `M = 113` for `tags-80`), **Hülsing–Rijneveld–Song (2016)** and **Ambainis–Hamburg–Unruh (2019)** prove a tight QROM multi-target preimage lower bound of **`Ω(√(2^n / M))`** (`2^124.75` for `tags-*-h256`, `2^124.05` for `legacy-124-h256`, `2^76.59` for `tags-80`).

---

## 5. Honest Caveats & Residual Attack Surfaces

Every cryptographic system has boundary conditions where margins shrink. Five concrete caveats apply to PQSB vaults:

1. **Confirmation Delay / 51% Reorg / Mempool Pinning (`S ∝ 1 / T_window^2`):** Because Zalka's parallelization scales quadratically with available time, every `10×` increase in mempool exposure cuts the required FTQC count `S` by **`100×`**. A 24-hour stall (low-fee congestion, RBF pinning, or a 51% mining attack withholding a spend for 144 blocks) reduces `S` by `144^2 = 20,736×` (`14.34` bits) relative to 1 block.
   - *Mitigation:* Broadcast PQSB spends with top-of-mempool fee rates, use **BIP-431 TRUC v3 + BIP-433 240-sat P2A CPFP (`src/truc.rs`)** to bump stuck spends without exposing a second opening or opening a pinning surface, and use **`tags-85-h256`** or **`tags-87-h256`** for large cold-storage vaults (where even a 24-hour stall at `1 µs` still demands `1.2 × 10^14`–`4.8 × 10^14` FTQCs / `3.1 × 10^20`–`1.3 × 10^21` physical qubits).
2. **Partial-Success / Low-Probability Heists (`S(p_succ) ≈ (4 / π²) · p_succ · S_full`):** An attacker willing to succeed on only `1%` of intercepted spends (`p_succ = 0.01`) shrinks `R_need` by `(2/π)√p_succ ≈ 0.0637×`, cutting required FTQCs and physical qubits by `~247×` (`~7.95` bits). At `10 min / 1 µs` (Lee et al.), `p_succ = 10^-2` still requires `~9.5 × 10^19` physical qubits for `tags-79-h256-turbo`, `~6.0 × 10^21` for `tags-85-h256`, and `~2.4 × 10^22` for `tags-87-h256`.
3. **At-Rest Multi-Target Exposure Upon Early `witnessScript` Disclosure (Why Pure-SHA-256 `OP_HASH256` Matters):**
   - Normally, a P2WSH vault hides its `witnessScript` behind `SHA256(witnessScript)` (`2^128` Grover) until the spend transaction is broadcast.
   - If `V` vaults have their `witnessScript` disclosed early (e.g., leaked watch-only bundles or address reuse), an attacker targeting *any one* of those `V` vaults faces `M = N · V` simultaneous targets (`√(2^n / (N · V))` Grover queries):
     - **`OP_HASH160` locks (`tags-80`, `N = 113`, `n = 160`):** Leaking `V = 2^20` (~1M) vaults drops any-vault preimage resistance to `2^66.6` Grover queries — well below NIST Category 1.
     - **Pure-SHA-256 `OP_HASH256` locks (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`, `N = 91`, `n = 256`):** Even if **`V = 2^30` (1 billion)** vaults leak their `witnessScript`, any-vault multi-target Grover preimage resistance remains **`2^109.75` queries** — comfortably above NIST Category 1.
4. **Bare Legacy On-Chain Exposure (`legacy-124` vs. `legacy-124-h256`):** Because bare legacy scripts embed their full script directly in the funding `scriptPubKey` (non-P2WSH), `legacy-124`'s `150` `SHA-1` and `206` `HASH160` commitments are public on-chain from funding time (`~2^76.8` offline multi-target Grover). **`legacy-124-h256`** eliminates that gap by replacing every commitment with 256-bit `OP_SHA256` (`73` scalar commitments) and `OP_HASH256` (`166` auxiliary commitments) in `9,997 B / 199 ops`, raising bare at-rest Grover security to **`2^124.05`** (`PQSB.legacyH256_grover_at_rest_124`). Both legacy kinds remain nonstandard and require direct miner submission to fund.
5. **`SIGHASH_ALL` Discipline & Post-CRQC Mining Parity:** Production locks commit every opening to `SIGHASH_ALL = 0x01`; `SIGHASH_ANYONECANPAY` (`0x81`) is never used without explicit authorization (and `src/truc.rs` strictly refuses `0x81` on TRUC v3 / P2A spends). Finally, a CRQC attempting quantum Proof-of-Work mining (`~2^80` hashes per block) faces the exact same Zalka 10-minute wall-clock barrier (`~10^15` FTQCs at `1 µs`), so quantum hardware does not grant a trivial 51% reorg shortcut either.

---

## 6. Soft-Fork Transition & Zero-Stranding Migration Path

Bitcoin's post-quantum soft-fork roadmap centers on three complementary proposals:

- **BIP-360 (P2MR — Pay-to-Merkle-Root):** A SegWit v2 output type mirroring Taproot (`P2TR`) **without the key-path spend**, removing long-exposure secp256k1 pubkey vulnerability while retaining Tapscript Merkle trees.
- **BIP-363 (`SHRINCS`) & `Hashstone`:** A hash-based post-quantum signature scheme combining a compact stateful `FXMSS / WOTS+C` tree (`548–4,615 B` signatures) with a stateless `SLH-DSA`-style fallback (`5,777 B`, `48 B` pubkey, pure SHA-256).
- **BIP-347 (`OP_CAT`):** Re-enables stack concatenation in Tapscript, allowing native Winternitz (`WOTS+`) / Lamport / Merkle-path verification inside P2MR leaves even before dedicated PQ signature opcodes activate.

### Zero-Stranding Migration Across Phases

Because `lygos-qsb` SegWit vaults are **100% standard P2WSH UTXOs** spendable on Bitcoin mainnet today with zero consensus changes, migrating to future native PQ outputs requires no protocol lock-in or emergency coordination:

1. **Today (Pre-Soft-Fork):** Fund `tags-79-h256-turbo`, `tags-85-h256`, or `tags-87-h256` P2WSH vaults (protected at rest by P2WSH + 256-bit `OP_HASH256` and in flight by `> 10^22–10^24` physical-qubit mempool resistance).
2. **Phase 1 (P2MR Activation):** New vaults can commit a PQSB `witnessScript` (or a PQSB leaf alongside a future PQ leaf) inside a P2MR Merkle root with identical at-rest quantum safety.
3. **Phase 2 (`SHRINCS` / `OP_CAT` Activation):** Existing `lygos-qsb` P2WSH vaults sweep directly to native `P2MR(SHRINCS)` or `P2MR(OP_CAT)` outputs via a **single standard PQSB spend transaction** — with zero user stranding, because the sweep itself remains quantum-safe in flight even if a CRQC already exists when the soft fork activates.

### Durable Components Across the Transition

| Component | Current Role | Post-Soft-Fork Durability (`P2MR` + `SHRINCS` / `OP_CAT`) |
|---|---|---|
| **Deterministic SLIP-21 Vault Derivation (`src/kind.rs`, `src/kdf.rs`)** | Domain-separated master → vault key & commitment tree | **Fully reusable:** `LockKind` extends cleanly with P2MR / `SHRINCS` / `OP_CAT` variants using frozen domain labels; stateful `SHRINCS` leaf counters slot alongside existing vault metadata. |
| **Air-Gap Recovery & Watch-Only Custody (`LygosLabs/pqsb-recover`)** | Offline signing, PSBT verification, chunked QR transport, watch bundles | **Fully reusable:** Cold-storage UX, chunked QR transport (directly suited to `548–5,777 B` `SHRINCS` witnesses), and PSBT verification transfer directly. |
| **Lean 4 Proof Stack (`proofs/pqsb-lean`, `proofs/introspection-lean`)** | Formal Bitcoin Script semantics, `Sha256RO`, `HashChain`, `ConcreteRefinement` | **High reuse:** Script conformance, BIP-143/BIP-341 sighash RO reductions, and `d`-link `HashChain` security extend directly to Tapscript, P2MR, `OP_CAT` Winternitz chains, and `SHRINCS` trees. |
| **GPU Search Infrastructure (`metal/`, `vulkan/`, `src/gpu.rs`)** | Epoch-parallel BIP-143 nonce grinding | **Transitional → Repurposable:** Not needed for native `SHRINCS` spends (reducing spend latency and witness size), while remaining essential for legacy P2WSH sweeps during migration and for `WOTS+C` checksum grinding if `OP_CAT` activates first. |

---

## References

- M. Amy, O. Di Matteo, V. Gheorghiu, M. Mosca, A. Parent, J. M. Schanck, *"Estimating the Cost of Generic Quantum Pre-image Attacks on SHA-2 and SHA-3,"* SAC 2016 (`arXiv:1603.09383`).
- A. Ambainis, M. Hamburg, D. Unruh, *"Quantum Security Proofs Using Semi-classical Oracles,"* CRYPTO 2019.
- C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *"Strengths and Weaknesses of Quantum Computing,"* SIAM J. Comput. 1997.
- G. Brassard, P. Høyer, M. Mosca, A. Tapp, *"Quantum Amplitude Amplification and Estimation,"* Contemporary Mathematics 2002.
- G. Brassard, P. Høyer, A. Tapp, *"Quantum Algorithm for the Collision Problem,"* LATIN 1998 (`quant-ph/9705002`).
- A. Chailloux, M. Naya-Plasencia, A. Schrottenloher, *"An Efficient Quantum Collision Search Algorithm and Implications on Symmetric Cryptography,"* ASIACRYPT 2017.
- C. Gidney, M. Ekerå, *"How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits,"* Quantum 2021.
- A. Hülsing, J. Rijneveld, F. Song, *"Mitigating Multi-Target Attacks in Hash-based Signatures,"* PKC 2016.
- S. Jaques, M. Naehrig, M. Roetteler, F. Virdia, *"Implementing Grover Oracles for Quantum Key Search on AES and LowMC,"* EUROCRYPT 2020.
- S. Jaques, J. M. Schanck, *"Quantum Cryptanalysis in the RAM Model: Claw-Finding Attacks on SIKE,"* CRYPTO 2019.
- J. Lee, S. Lee, J. Lee, D. Choi, *"Quantum Circuit Design for SHA-256,"* ICISC 2021 (LNCS 13218) / IET Information Security 2023.
- D. Litinski, *"How to compute a 256-bit elliptic curve private key with only 50 million Toffoli gates,"* `arXiv:2306.08585` (2023).
- M. Roetteler, M. Naehrig, K. M. Svore, K. Lauter, *"Quantum Resource Estimates for Computing Elliptic Curve Discrete Logarithms,"* ASIACRYPT 2017.
- C. Zalka, *"Grover's quantum searching algorithm is optimal,"* Phys. Rev. A 60, 2746 (1999) (`quant-ph/9711070`).
