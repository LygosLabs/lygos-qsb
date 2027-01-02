# `lygos-qsb-multisig`

Production-hardened, zero-RIPEMD (`OP_HASH256` + `OP_SHA256`), lattice-free post-quantum Bitcoin multisig crate built cleanly on `lygos-qsb`.

Every script construction satisfies Bitcoin Core's `<= 3,600 B` P2WSH standardness limit, `<= 201` consensus opcode cap, `0` `[64..=73]` DER dead-zone hits, zero `OP_RIPEMD160` / `OP_HASH160` opcodes (`~124.8 b` multi-target Grover resistance at rest), and is verified end-to-end against **real Bitcoin Core 26.0** (`bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT`) and pure-Rust `Flags::STANDARD`.

---

## Modules & Production Profiles

### 1. `shamir_2of3` — Next-Gen 3-Phone `2-of-3` Zero-RIPEMD PQSB

Zero insider penalty against 1 rogue signer + CRQC (`OP_2 <3 pks> OP_3 OP_CHECKMULTISIGVERIFY` + single-bank `H = 9` zero-RIPEMD pool).

| Profile | Pool `N` | Tags `g` | Gate Limits `D` | Pad | Script / Ops | Uncond. PQ | `μ` | Tight / Hub Preimage | `hi36` / `1-QR` Opening |
|---|---:|---:|---|---:|---|---:|---:|---|---|
| `Turbo79` | `78` | `5` | `[58, 59×4, 58, 59×3]` | `4 B` | `2,966 B / 201` | `78.9994 b` | `1` | `D_5 = 244 B / D_9 = 166 B` | `351 B` / **`485 B`** |
| `Tags87` | `78` | `5` | `[58, 59×7, 57]` | `18 B` | `2,980 B / 201` | `86.9986 b` | `1` | `D_8 = 206 B / D_9 = 180 B` | `351 B` / **`485 B`** |
| `Tags85Fast` | `85` | `4` | `[58, 59×7, 57]` | `18 B` | `3,209 B / 201` | `85.00 b` | `≤ 4` | `D_8 = 206 B / D_9 = 180 B` | `383 B` / `453 B` |

- **4-Round Malicious 3-Way Rotated `3PC-GC` (`gc3pc`):** Zero-OT constant-round rotated garbled circuit (`G0, G1, E` rotating across `N/3` slices) using optimized minimal-AND `SHA-256d` (`56,833` ANDs/commit), hardware AES-NI `GKWY20` Theorem 4 TCCR (with bit-exact portable fallback), `32 B` `SHA256(GC)` + input-label commitments + aggregate output-label MACs. Simultaneously outputs `C_j`, `hi36(s_j)`, and 3-Seed RSS `Tag_j` shares at **`0` extra AND gates**.
- **`1-RT / 1-QR` (`485 B`) Zero-Secret `hi36` Selective-Opening Spend:** Phone A grinds full multi-output + change `SIGHASH_ALL` transactions using only `SetupPublic.packed_hi36` (`351 B`, zero opening secrets). Phone B independently verifies the spend and emits `SpendOpeningQr` (`485 B` = `9 × 28 B` `lo224` gate shares + `5 × 32 B` tag shares + `64 B` compact ECDSA sig + `9 B` header), leaving **`69/78` scalars unopened**.

---

### 2. `shamir_3of5` — Institutional `3-of-5` Zero-RIPEMD PQSB Treasury

Leading `OP_3 <5 pks> OP_5 OP_CHECKMULTISIGVERIFY` (`173 B`, `6` ops), zero insider penalty against **2 rogue signers + CRQC**.

| Profile | Pool `N` | Tags `g` | Gate Limits `D` | Script / Ops | Uncond. PQ | `μ` | `hi36` Table | Unopened Scalars |
|---|---:|---:|---|---|---:|---:|---:|---:|
| `Turbo79` | `74` | `5` | `[58, 59×7, 58]` | `2,914 B / 201` | `79.00 b` | `1` | `333 B` | `65 / 74` |
| `Tags87` | `74` | `5` | `[58, 59×7, 57]` | `2,914 B / 201` | `87.00 b` | `1` | `333 B` | `65 / 74` |
| `Tags85Fast` | `81` | `4` | `[58, 59×7, 57]` | `3,143 B / 201` | `85.00 b` | `≤ 4` | `365 B` | `72 / 81` |

- **`10`-Share `GF(2)` `5PC` `BGIN19` RSS (`t = 2/5` Honest Majority):** Bit-sliced 64-lane replicated secret sharing over all `C(5, 3) = 10` 3-subsets (`6` held / `4` missing per party; every pair of 2 colluding signers misses exactly `1` subset). Computes exact `C_j = SHA256d`, `hi36(s_j)`, and `10`-share RSS `Tag_j` in `4` bits/AND/party bidirectional wire with malicious multiplication verification.
- **`1-RT` `hi36` Selective-Opening Spend:** Any `3-of-5` quorum completes a spend in 1 round-trip with each cosigner releasing only its assigned missing subset shares for the `9` chosen gates (`lo224`) and `g` chosen tags, leaving `65/74` scalars unopened.

---

### 3. `imm_ss` — Zero-Wait `ImmSS-2of3` (`2 Phones + Stateless Pi-Zero SeedSigner`)

Uses **Hub-CMSV + Post-ENDIF `OP_CODESEPARATOR`** (`OP_IF <C_Hot> OP_ELSE <pad*OP_0> <C_Cold> OP_ENDIF OP_CODESEPARATOR ... OP_15 CMSV + 3× CSV + OP_2 <pk_H1> <pk_H2> <pk_C> OP_3 CMSV + 41 B pad`):
- **Zero 30-day CSV delay:** `Hot1 + Cold` and `Hot2 + Cold` spend immediately with `2-of-3` ECDSA forever.
- **Exact Dual-52 Alignment:** `D_6 = 372 B` (`mod 64 = 52`) and `D_9 = 308 B` (`mod 64 = 52`) across all three profiles.
- **100% Stateless SeedSigner Wire Protocol:** Post-ENDIF `OP_CODESEPARATOR` strips `C_Hot` and `C_Cold` out of all `D_0..D_9`. `SeedSigner::enroll_vault` emits a `16 B` `enrollment_mac = HMAC(cold_seed, vault_idx || n_hot || n_cold || pk_Hot1 || pk_Hot2 || SHA256(C_Hot))`. On spend, the phone sends a **`<= 253 B`** `SpendRequest` (`240 B` for 2-output payment+change = **1 static V11-L QR code**), and `SeedSigner::sign_request` verifies the MAC + all 9 gates + schedule + `μ` bound without storing or receiving `C_Hot`, returning an exact **`516 B`** `SpendResponse`.

| Profile | Split `(N_hot, N_cold)` | Script / Ops | Dead Zone | Dual-52 `D_6 / D_9` | Hot `μ` | Cold `μ` |
|---|---|---|---:|---|---:|---:|
| `Balanced` | `(55, 40)` | `3,585 B / 200` | `0` | `372 B / 308 B` | `1` (`79 b`) | `≤ 8` (`76 b`) |
| `FastCold` | `(52, 43)` | `3,582 B / 200` | `0` | `372 B / 308 B` | `1` (`79 b`) | `≤ 4` (`77 b`) |
| `PhoneOnly` | `(48, 47)` | `3,578 B / 200` | `0` | `372 B / 308 B` | `≤ 4` | `≤ 4` |

---

## Security Hardening Matrix (`H1`–`H5` & `G1`–`G4`)

| Finding | Fix Implemented | Regression Proof |
|---|---|---|
| **`H1`** | `hi16_offsets` exported directly as `16` Free-XOR output wires (`256 → 272` outputs, `0` extra ANDs) inside Circuit B and authenticated via output-label MAC + Dual-Execution equality. | `regression_h1_hi16_bit15_flip_rejected_and_zero_shares_leak` |
| **`H2`** | Single-use `burned_spend_txid` enforcement on `HotParty::open_for_spend` / `Party2of3Vault` / `Party3of5Vault`, full `public.validate()`, and `validate_canonical_spend_tx`. | `live_imm_ss_all_3_quorums_seedsigner_wire_and_core26_verified` |
| **`H3` / `G3`** | `require_nonzero_seed` on all seeds/session IDs; distinct session IDs & explicit `GcDirection` tags in Dual-Execution preventing reflection attacks. | `audit_h3_h4_g1_g2_g3_g4_hardening_regressions` |
| **`H4`** | Checked `hi32_safe_bounds` (rejects `d <= 56` without underflow) and `hi36_safe_bounds` (safe down to `d = 56`, rejects `d <= 55`). | `audit_h3_h4_g1_g2_g3_g4_hardening_regressions` |
| **`H5`** | `ZeroizeOnDrop` + redacted `Debug` on every secret struct; full `secp256k1::PublicKey::from_slice` curve validation. | Crate-wide invariant |
| **`G1`** | `session_id` + `GcDirection` bound into every `secp256k1` Endemic Base OT point, key, pad, IKNP PRG, and KOS15 `chi` challenge. | `audit_h3_h4_g1_g2_g3_g4_hardening_regressions` |
| **`G2`** | `WireReader` enforces strict static byte/count caps prior to allocation across every binary wire codec. | `audit_h3_h4_g1_g2_g3_g4_hardening_regressions` |
| **`G4`** | `validate_aligned_cell_prefixes` enforced on setup/garble/eval and bound into every transcript digest. | `audit_h3_h4_g1_g2_g3_g4_hardening_regressions` |

---

## Measured Benchmarks & Bitcoin Core 26.0 Verification

Measured on AMD Ryzen 9 5950X (16C/32T, AES-NI + SHA-NI, `--release --test-threads=1`):

| Benchmark / Verification | Measured Result |
|---|---|
| Minimal-AND `SHA-256d` Circuit B (`prefix = 0x1234`, `2PC + H1` & `3PC + hi20 + Tag_j`) | **`56,833` ANDs** (`0` extra ANDs for `H1` / `Tag_j`), AES-NI == portable bit-exact |
| 4-Round Rotated `3PC-GC` Vault #0 Mint (`N = 78`, `shamir-2of3`) | **`273.5 ms`** (5/5 single-bit fault-injection attacks rejected) |
| Live Prod `shamir-2of3::Turbo79` (`78.9994 b`, 2-output `SIGHASH_ALL`, `485 B` 1-QR, `1,364 vB`) | `P0+P1`: **`96.2 ms`**, `P0+P2`: **`105.9 ms`**, `P1+P2`: **`339.4 ms`** (Core 26.0 PASS) |
| `10`-Share `GF(2)` `5PC` `BGIN19` RSS Mint (`t = 2/5`, bit-sliced 64-lane) | `N = 74`: **`14.3 ms`** (`2.50 MB/p` wire); `N = 81`: **`14.4 ms`** (`2.73 MB/p` wire) |
| Live Prod `shamir-3of5::Turbo79` (`79.00 b`, 2-output `SIGHASH_ALL`, `1,369 vB`) | `{0,1,2}`: **`883.6 ms`**, `{0,2,4}`: **`532.5 ms`**, `{2,3,4}`: **`678.5 ms`** (Core 26.0 PASS) |
| Hardened Dual-Exec `2PC-GC` Mint (`ImmSS-2of3`, `N_hot = 55`, `H1` + 128-OT KOS15) | **`379.7 ms`** |
| Stateless `SeedSigner::sign_request` (`240 B <= 253 B` `SpendRequest` -> `516 B` `SpendResponse`) | **`3.47–3.63 ms`** (`Hot1+Cold` & `Hot2+Cold` `1,519 vB`, Core 26.0 PASS) |
| **Bitcoin Core 26.0 (`VERIFY_ALL_PRE_TAPROOT`) + `Flags::STANDARD` Totals** | **`10 / 10` valid spends ACCEPTED**, **`17 / 17` adversarial attacks REJECTED**, **`9 / 9` prod profile audits PASS** |

## Quick Verification

From the repository root:

```bash
cargo fmt --all -- --check
cargo clippy --workspace --lib -- -D warnings
cargo test -p lygos-qsb-multisig --release --locked
```
