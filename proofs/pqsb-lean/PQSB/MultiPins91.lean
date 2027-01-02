/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Pure-SHA-256 single-bank `N = 91, H = 9, g = 4` P2WSH locks (`v0.5.0`), matching
`src/tags_h256.rs`:

* **`W1a`** (`P2ad(0,1) | F21a(2,3,4) | J4i(5,6,7) | F1(8) | POP×2`, `μ ≤ 1`):
  - `tags-79-h256-turbo`: `D = [58, 59×5, 58, 59×2]`, `2^-78.994` matched / `2^-78.999` RO
  - `tags-87-h256`: `D = [58, 59×5, 58, 59, 58]`, `2^-86.850` matched / `2^-86.999` RO
* **`W2-Opt9`** (`F1(0) | P2ad(1,2) | F21a(3,4,5) | P2ad(6,7) | F1(8) | POP×3`, `μ ≤ 4`):
  - `tags-85-h256`: `D = [58, 59×5, 58, 59, 58]`, `2^-84.850` matched / `2^-84.999` RO

Both schedules remove `13` commitments (`9` openings + `4` tags, leaving `78` in the pool) using
pure `OP_HASH256` (openings) and `OP_SHA256` (tags) — zero `OP_SHA1`, zero `OP_RIPEMD160`, zero
`OP_HASH160`. Every tag is removed strictly after the openings determining its depth, so the four
tags are uniquely determined by the nine openings.

This file formalizes:
1. Both `W1a` and `W2-Opt9` pool rules (`tagH256PoolRun`), deterministic evaluators (`tagH256Eval`),
   and depth-driven script rules (`tagH256PoolRunDepth`), with their equivalence on duplicate-free
   pools, permutation/disjointness invariants, tag uniqueness, and the 1-byte `CScriptNum` bound
   `w_ℓ ≤ 94 < 128`.
2. Arrangements (`IsTagH256Arrangement`, `tagH256ArrangementCount`), equality of order count and
   pair count (`tagH256OrderCount_eq`), invariance under exposing tags of opened entries
   (`isTagH256Arrangement_iff_union`), closed form (`TagH256Closed`), and kernel-verified
   arrangement search (`tagH256Search`, `tagH256ArrangementCount_eq_of_search`) for BOTH schedules.
3. Kernel-verified sample vectors (`μ = 1`, `μ = 2`, and `eval = none` rejects) for both schedules.
4. Packing condition for `N = 91`, matched-key secp256k1 targets for `tags-79-h256-turbo`,
   `tags-85-h256` (`μ ≤ 4`), and `tags-87-h256`, raw `(91)_9` nonce counts, and exact combinatorial
   valid-tuple counts (`55.1758%` for `W1a`, `83.9484%` for `W2-Opt9`) for `TwoLevelParams.lean`.
-/
module

public import PQSB.MultiPins113

@[expose] public section

set_option exponentiation.threshold 600
set_option linter.concreteInstances false

namespace PQSB

open Finset

/-! ### Schedule selection, pool size, and window profiles (`N = 91, H = 9, g = 4`) -/

/-- The two `N = 91, H = 9, g = 4` pure-SHA-256 pick schedules shipped in `v0.5.0`:
- `w1a`: `P2ad(0,1) | F21a(2,3,4) | J4i(5,6,7) | F1(8) | POP×2` (`tags-79-h256-turbo`, `tags-87-h256`)
- `w2Opt9`: `F1(0) | P2ad(1,2) | F21a(3,4,5) | P2ad(6,7) | F1(8) | POP×3` (`tags-85-h256`) -/
inductive TagH256Schedule where
  | w1a
  | w2Opt9
  deriving DecidableEq, Repr

/-- Single-bank active commitment pool size (`N = 91`). -/
def multiPins91N : ℕ := 91

/-- Production window profile `d = [58, 59, 59, 59, 59, 59, 58, 59, 59]` of `tags-79-h256-turbo`. -/
def tags79TurboD : Fin 9 → ℕ := ![58, 59, 59, 59, 59, 59, 58, 59, 59]

/-- Sorted window profile `[58, 58, 59×7]` of `tags-79-h256-turbo`. -/
def tags79TurboDSorted : Fin 9 → ℕ := ![58, 58, 59, 59, 59, 59, 59, 59, 59]

/-- Production window profile `d = [58, 59, 59, 59, 59, 59, 58, 59, 58]` of `tags-87-h256` and
`tags-85-h256` (`3×58` at gates 0, 6, 8; exact Dual-52 `D_6 = 244 B / D_9 = 180 B`). -/
def tags87H256D : Fin 9 → ℕ := ![58, 59, 59, 59, 59, 59, 58, 59, 58]

/-- Sorted window profile `[58, 58, 58, 59×6]` of `tags-87-h256` and `tags-85-h256`. -/
def tags87H256DSorted : Fin 9 → ℕ := ![58, 58, 58, 59, 59, 59, 59, 59, 59]

/-- Production window profile of `tags-85-h256` (identical `3×58, 6×59` profile as `tags-87-h256`). -/
abbrev tags85H256D : Fin 9 → ℕ := tags87H256D

/-- Sorted window profile of `tags-85-h256`. -/
abbrev tags85H256DSorted : Fin 9 → ℕ := tags87H256DSorted


/-! ### Parameterized pool rules for `W1a` and `W2-Opt9` (`N = 91, H = 9, g = 4`) -/

section TagH256PoolRule

variable {α : Type*} [DecidableEq α]

/-- `u_ℓ`: stack items lying above the pool when gate `ℓ`'s variable `OP_ROLL` runs:
- `w1a`: `(2, 3, 4, 5, 6, 5, 6, 7, 2)`
- `w2Opt9`: `(0, 2, 3, 4, 5, 6, 4, 5, 3)` -/
def tagH256Above : TagH256Schedule → Fin 9 → ℕ
  | .w1a    => ![2, 3, 4, 5, 6, 5, 6, 7, 2]
  | .w2Opt9 => ![0, 2, 3, 4, 5, 6, 4, 5, 3]

/-- Pool depth `r_ℓ = w_ℓ - u_ℓ` reached by witness number `w_ℓ`. -/
def tagH256Depth (sched : TagH256Schedule) (w : Fin 9 → ℕ) (ℓ : Fin 9) : ℤ :=
  (w ℓ : ℤ) - tagH256Above sched ℓ

/-- Witness numbers `w_ℓ = r_ℓ + u_ℓ` from pool depths `r`. -/
def tagH256Numbers (sched : TagH256Schedule) (r : Fin 9 → ℕ) : Fin 9 → ℕ :=
  fun ℓ => r ℓ + tagH256Above sched ℓ

/-- Tag 0 pool depth: `w_4 - 3` (`w1a`) or `w_5 - 3` (`w2Opt9`). -/
def tagH256Join0 : TagH256Schedule → (Fin 9 → ℕ) → ℤ
  | .w1a,    w => (w 4 : ℤ) - 3
  | .w2Opt9, w => (w 5 : ℤ) - 3

/-- Tag 1 pool depth: `w_5 - w_6 + w_7 - 2` (`w1a`, immediate `J4i`) or `|w_6 - w_7| - 2`
(`w2Opt9`, deferred `POP×3`). -/
def tagH256Join1 : TagH256Schedule → (Fin 9 → ℕ) → ℤ
  | .w1a,    w => (w 5 : ℤ) - w 6 + w 7 - 2
  | .w2Opt9, w => (((w 6 : ℤ) - w 7).natAbs : ℤ) - 2

/-- Tag 2 pool depth: `|w_2 - w_3| - 1` (`w1a`) or `|w_3 - w_4| - 1` (`w2Opt9`). -/
def tagH256Join2 : TagH256Schedule → (Fin 9 → ℕ) → ℤ
  | .w1a,    w => (((w 2 : ℤ) - w 3).natAbs : ℤ) - 1
  | .w2Opt9, w => (((w 3 : ℤ) - w 4).natAbs : ℤ) - 1

/-- Tag 3 pool depth: `|w_0 - w_1|` (`w1a`) or `|w_1 - w_2|` (`w2Opt9`). -/
def tagH256Join3 : TagH256Schedule → (Fin 9 → ℕ) → ℤ
  | .w1a,    w => (((w 0 : ℤ) - w 1).natAbs : ℤ)
  | .w2Opt9, w => (((w 1 : ℤ) - w 2).natAbs : ℤ)

/-- **Pool rule as a check** for `sched ∈ {w1a, w2Opt9}`: removes 9 openings and 4 tags in script
order and accepts when every tag depth matches its join. -/
def tagH256PoolRun (sched : TagH256Schedule) (pool : List α) (es : Fin 9 → α) (ts : Fin 4 → α) :
    Option ((Fin 9 → ℕ) × List α) :=
  match sched with
  | .w1a =>
    (takeEntry pool (es 1)).bind fun r1 =>
    (takeEntry r1.2 (es 0)).bind fun r0 =>
    (takeEntry r0.2 (es 4)).bind fun r4 =>
    (takeEntry r4.2 (es 3)).bind fun r3 =>
    (takeEntry r3.2 (es 2)).bind fun r2 =>
    (takeEntry r2.2 (ts 0)).bind fun rt0 =>
    (takeEntry rt0.2 (es 7)).bind fun r7 =>
    (takeEntry r7.2 (es 6)).bind fun r6 =>
    (takeEntry r6.2 (es 5)).bind fun r5 =>
    (takeEntry r5.2 (ts 1)).bind fun rt1 =>
    (takeEntry rt1.2 (es 8)).bind fun r8 =>
    (takeEntry r8.2 (ts 2)).bind fun rt2 =>
    (takeEntry rt2.2 (ts 3)).bind fun rt3 =>
    let w := tagH256Numbers .w1a ![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1]
    if (rt0.1 : ℤ) = tagH256Join0 .w1a w ∧ (rt1.1 : ℤ) = tagH256Join1 .w1a w ∧
        (rt2.1 : ℤ) = tagH256Join2 .w1a w ∧ (rt3.1 : ℤ) = tagH256Join3 .w1a w then
      some (w, rt3.2)
    else none
  | .w2Opt9 =>
    (takeEntry pool (es 0)).bind fun r0 =>
    (takeEntry r0.2 (es 2)).bind fun r2 =>
    (takeEntry r2.2 (es 1)).bind fun r1 =>
    (takeEntry r1.2 (es 5)).bind fun r5 =>
    (takeEntry r5.2 (es 4)).bind fun r4 =>
    (takeEntry r4.2 (es 3)).bind fun r3 =>
    (takeEntry r3.2 (ts 0)).bind fun rt0 =>
    (takeEntry rt0.2 (es 7)).bind fun r7 =>
    (takeEntry r7.2 (es 6)).bind fun r6 =>
    (takeEntry r6.2 (es 8)).bind fun r8 =>
    (takeEntry r8.2 (ts 1)).bind fun rt1 =>
    (takeEntry rt1.2 (ts 2)).bind fun rt2 =>
    (takeEntry rt2.2 (ts 3)).bind fun rt3 =>
    let w := tagH256Numbers .w2Opt9 ![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1]
    if (rt0.1 : ℤ) = tagH256Join0 .w2Opt9 w ∧ (rt1.1 : ℤ) = tagH256Join1 .w2Opt9 w ∧
        (rt2.1 : ℤ) = tagH256Join2 .w2Opt9 w ∧ (rt3.1 : ℤ) = tagH256Join3 .w2Opt9 w then
      some (w, rt3.2)
    else none

/-- **Deterministic post-tag evaluator** (mirroring `eval_schedule` in `src/tags_h256.rs`). -/
def tagH256Eval (sched : TagH256Schedule) (pool : List α) (es : Fin 9 → α) :
    Option ((Fin 4 → α) × (Fin 9 → ℕ) × List α) :=
  match sched with
  | .w1a =>
    (takeEntry pool (es 1)).bind fun r1 =>
    (takeEntry r1.2 (es 0)).bind fun r0 =>
    (takeEntry r0.2 (es 4)).bind fun r4 =>
    (takeEntry r4.2 (es 3)).bind fun r3 =>
    (takeEntry r3.2 (es 2)).bind fun r2 =>
    let w0 := r0.1 + 2; let w1 := r1.1 + 3
    let w2 := r2.1 + 4; let w3 := r3.1 + 5; let w4 := r4.1 + 6
    (takeAtIdx r2.2 ((w4 : ℤ) - 3)).bind fun rt0 =>
    (takeEntry rt0.2 (es 7)).bind fun r7 =>
    (takeEntry r7.2 (es 6)).bind fun r6 =>
    (takeEntry r6.2 (es 5)).bind fun r5 =>
    let w5 := r5.1 + 5; let w6 := r6.1 + 6; let w7 := r7.1 + 7
    (takeAtIdx r5.2 ((w5 : ℤ) - w6 + w7 - 2)).bind fun rt1 =>
    (takeEntry rt1.2 (es 8)).bind fun r8 =>
    let w8 := r8.1 + 2
    (takeAtIdx r8.2 ((((w2 : ℤ) - w3).natAbs : ℤ) - 1)).bind fun rt2 =>
    (takeAtIdx rt2.2 ((((w0 : ℤ) - w1).natAbs : ℤ))).map fun rt3 =>
    (![rt0.1, rt1.1, rt2.1, rt3.1], ![w0, w1, w2, w3, w4, w5, w6, w7, w8], rt3.2)
  | .w2Opt9 =>
    (takeEntry pool (es 0)).bind fun r0 =>
    (takeEntry r0.2 (es 2)).bind fun r2 =>
    (takeEntry r2.2 (es 1)).bind fun r1 =>
    (takeEntry r1.2 (es 5)).bind fun r5 =>
    (takeEntry r5.2 (es 4)).bind fun r4 =>
    (takeEntry r4.2 (es 3)).bind fun r3 =>
    let w0 := r0.1; let w1 := r1.1 + 2; let w2 := r2.1 + 3
    let w3 := r3.1 + 4; let w4 := r4.1 + 5; let w5 := r5.1 + 6
    (takeAtIdx r3.2 ((w5 : ℤ) - 3)).bind fun rt0 =>
    (takeEntry rt0.2 (es 7)).bind fun r7 =>
    (takeEntry r7.2 (es 6)).bind fun r6 =>
    (takeEntry r6.2 (es 8)).bind fun r8 =>
    let w6 := r6.1 + 4; let w7 := r7.1 + 5; let w8 := r8.1 + 3
    (takeAtIdx r8.2 ((((w6 : ℤ) - w7).natAbs : ℤ) - 2)).bind fun rt1 =>
    (takeAtIdx rt1.2 ((((w3 : ℤ) - w4).natAbs : ℤ) - 1)).bind fun rt2 =>
    (takeAtIdx rt2.2 ((((w1 : ℤ) - w2).natAbs : ℤ))).map fun rt3 =>
    (![rt0.1, rt1.1, rt2.1, rt3.1], ![w0, w1, w2, w3, w4, w5, w6, w7, w8], rt3.2)

/-- **Depth-driven pool rule of Bitcoin Script** (mirroring `entries_of` in `src/tags_h256.rs`). -/
def tagH256PoolRunDepth (sched : TagH256Schedule) (pool : List α) (w : Fin 9 → ℕ) :
    Option ((Fin 9 → α) × (Fin 4 → α) × List α) :=
  match sched with
  | .w1a =>
    (takeAtIdx pool (tagH256Depth .w1a w 1)).bind fun r1 =>
    (takeAtIdx r1.2 (tagH256Depth .w1a w 0)).bind fun r0 =>
    (takeAtIdx r0.2 (tagH256Depth .w1a w 4)).bind fun r4 =>
    (takeAtIdx r4.2 (tagH256Depth .w1a w 3)).bind fun r3 =>
    (takeAtIdx r3.2 (tagH256Depth .w1a w 2)).bind fun r2 =>
    (takeAtIdx r2.2 (tagH256Join0 .w1a w)).bind fun rt0 =>
    (takeAtIdx rt0.2 (tagH256Depth .w1a w 7)).bind fun r7 =>
    (takeAtIdx r7.2 (tagH256Depth .w1a w 6)).bind fun r6 =>
    (takeAtIdx r6.2 (tagH256Depth .w1a w 5)).bind fun r5 =>
    (takeAtIdx r5.2 (tagH256Join1 .w1a w)).bind fun rt1 =>
    (takeAtIdx rt1.2 (tagH256Depth .w1a w 8)).bind fun r8 =>
    (takeAtIdx r8.2 (tagH256Join2 .w1a w)).bind fun rt2 =>
    (takeAtIdx rt2.2 (tagH256Join3 .w1a w)).map fun rt3 =>
    (![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1],
     ![rt0.1, rt1.1, rt2.1, rt3.1], rt3.2)
  | .w2Opt9 =>
    (takeAtIdx pool (tagH256Depth .w2Opt9 w 0)).bind fun r0 =>
    (takeAtIdx r0.2 (tagH256Depth .w2Opt9 w 2)).bind fun r2 =>
    (takeAtIdx r2.2 (tagH256Depth .w2Opt9 w 1)).bind fun r1 =>
    (takeAtIdx r1.2 (tagH256Depth .w2Opt9 w 5)).bind fun r5 =>
    (takeAtIdx r5.2 (tagH256Depth .w2Opt9 w 4)).bind fun r4 =>
    (takeAtIdx r4.2 (tagH256Depth .w2Opt9 w 3)).bind fun r3 =>
    (takeAtIdx r3.2 (tagH256Join0 .w2Opt9 w)).bind fun rt0 =>
    (takeAtIdx rt0.2 (tagH256Depth .w2Opt9 w 7)).bind fun r7 =>
    (takeAtIdx r7.2 (tagH256Depth .w2Opt9 w 6)).bind fun r6 =>
    (takeAtIdx r6.2 (tagH256Depth .w2Opt9 w 8)).bind fun r8 =>
    (takeAtIdx r8.2 (tagH256Join1 .w2Opt9 w)).bind fun rt1 =>
    (takeAtIdx rt1.2 (tagH256Join2 .w2Opt9 w)).bind fun rt2 =>
    (takeAtIdx rt2.2 (tagH256Join3 .w2Opt9 w)).map fun rt3 =>
    (![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1],
     ![rt0.1, rt1.1, rt2.1, rt3.1], rt3.2)

theorem tagH256PoolRun_w1a_eq_some_iff {pool : List α} {es : Fin 9 → α} {ts : Fin 4 → α}
    {w : Fin 9 → ℕ} {rest : List α} :
    tagH256PoolRun .w1a pool es ts = some (w, rest) ↔
      ∃ j1 p1 j0 p2 j4 p3 j3 p4 j2 p5 rt0 p6 j7 p7 j6 p8 j5 p9 rt1 p10 j8 p11 rt2 p12 rt3,
        takeEntry pool (es 1) = some (j1, p1) ∧
        takeEntry p1 (es 0) = some (j0, p2) ∧
        takeEntry p2 (es 4) = some (j4, p3) ∧
        takeEntry p3 (es 3) = some (j3, p4) ∧
        takeEntry p4 (es 2) = some (j2, p5) ∧
        takeEntry p5 (ts 0) = some (rt0, p6) ∧
        takeEntry p6 (es 7) = some (j7, p7) ∧
        takeEntry p7 (es 6) = some (j6, p8) ∧
        takeEntry p8 (es 5) = some (j5, p9) ∧
        takeEntry p9 (ts 1) = some (rt1, p10) ∧
        takeEntry p10 (es 8) = some (j8, p11) ∧
        takeEntry p11 (ts 2) = some (rt2, p12) ∧
        takeEntry p12 (ts 3) = some (rt3, rest) ∧
        w = tagH256Numbers .w1a ![j0, j1, j2, j3, j4, j5, j6, j7, j8] ∧
        (rt0 : ℤ) = tagH256Join0 .w1a w ∧ (rt1 : ℤ) = tagH256Join1 .w1a w ∧
        (rt2 : ℤ) = tagH256Join2 .w1a w ∧ (rt3 : ℤ) = tagH256Join3 .w1a w := by
  constructor
  · intro h
    unfold tagH256PoolRun at h
    obtain ⟨⟨j1, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j0, p2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j4, p3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j3, p4⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j2, p5⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt0, p6⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j7, p7⟩, h7, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j6, p8⟩, h8, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j5, p9⟩, h9, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt1, p10⟩, h10, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j8, p11⟩, h11, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt2, p12⟩, h12, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt3, r⟩, h13, hc⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at hc
    split_ifs at hc with hck
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
    exact ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
      rt1, p10, j8, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, hck⟩
  · rintro ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
      rt1, p10, j8, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, hck⟩
    unfold tagH256PoolRun
    rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
      h5, Option.bind_some, h6, Option.bind_some, h7, Option.bind_some, h8, Option.bind_some,
      h9, Option.bind_some, h10, Option.bind_some, h11, Option.bind_some, h12, Option.bind_some,
      h13, Option.bind_some]
    simp only [hck, and_self, ↓reduceIte]

theorem tagH256PoolRun_w2_eq_some_iff {pool : List α} {es : Fin 9 → α} {ts : Fin 4 → α}
    {w : Fin 9 → ℕ} {rest : List α} :
    tagH256PoolRun .w2Opt9 pool es ts = some (w, rest) ↔
      ∃ j0 p1 j2 p2 j1 p3 j5 p4 j4 p5 j3 p6 rt0 p7 j7 p8 j6 p9 j8 p10 rt1 p11 rt2 p12 rt3,
        takeEntry pool (es 0) = some (j0, p1) ∧
        takeEntry p1 (es 2) = some (j2, p2) ∧
        takeEntry p2 (es 1) = some (j1, p3) ∧
        takeEntry p3 (es 5) = some (j5, p4) ∧
        takeEntry p4 (es 4) = some (j4, p5) ∧
        takeEntry p5 (es 3) = some (j3, p6) ∧
        takeEntry p6 (ts 0) = some (rt0, p7) ∧
        takeEntry p7 (es 7) = some (j7, p8) ∧
        takeEntry p8 (es 6) = some (j6, p9) ∧
        takeEntry p9 (es 8) = some (j8, p10) ∧
        takeEntry p10 (ts 1) = some (rt1, p11) ∧
        takeEntry p11 (ts 2) = some (rt2, p12) ∧
        takeEntry p12 (ts 3) = some (rt3, rest) ∧
        w = tagH256Numbers .w2Opt9 ![j0, j1, j2, j3, j4, j5, j6, j7, j8] ∧
        (rt0 : ℤ) = tagH256Join0 .w2Opt9 w ∧ (rt1 : ℤ) = tagH256Join1 .w2Opt9 w ∧
        (rt2 : ℤ) = tagH256Join2 .w2Opt9 w ∧ (rt3 : ℤ) = tagH256Join3 .w2Opt9 w := by
  constructor
  · intro h
    unfold tagH256PoolRun at h
    obtain ⟨⟨j0, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j2, p2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j1, p3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j5, p4⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j4, p5⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j3, p6⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt0, p7⟩, h7, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j7, p8⟩, h8, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j6, p9⟩, h9, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j8, p10⟩, h10, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt1, p11⟩, h11, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt2, p12⟩, h12, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt3, r⟩, h13, hc⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at hc
    split_ifs at hc with hck
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
    exact ⟨j0, p1, j2, p2, j1, p3, j5, p4, j4, p5, j3, p6, rt0, p7, j7, p8, j6, p9,
      j8, p10, rt1, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, hck⟩
  · rintro ⟨j0, p1, j2, p2, j1, p3, j5, p4, j4, p5, j3, p6, rt0, p7, j7, p8, j6, p9,
      j8, p10, rt1, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, hck⟩
    unfold tagH256PoolRun
    rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
      h5, Option.bind_some, h6, Option.bind_some, h7, Option.bind_some, h8, Option.bind_some,
      h9, Option.bind_some, h10, Option.bind_some, h11, Option.bind_some, h12, Option.bind_some,
      h13, Option.bind_some]
    simp only [hck, and_self, ↓reduceIte]

/-- **Permutation invariant** for both schedules: the 9 openings, 4 tags, and surviving pool form
a permutation of the initial pool. -/
theorem tagH256PoolRun_perm {sched : TagH256Schedule} {pool : List α} {es : Fin 9 → α}
    {ts : Fin 4 → α} {w : Fin 9 → ℕ} {rest : List α}
    (h : tagH256PoolRun sched pool es ts = some (w, rest)) :
    (List.ofFn es ++ List.ofFn ts ++ rest).Perm pool := by
  have hof : List.ofFn es ++ List.ofFn ts ++ rest
      = [es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, es 8, ts 0, ts 1, ts 2, ts 3] ++ rest := by
    simp [List.ofFn_succ]
  rw [hof]
  cases sched with
  | w1a =>
    obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
      rt1, p10, j8, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ :=
      tagH256PoolRun_w1a_eq_some_iff.mp h
    have hcomb : (es 1 :: es 0 :: es 4 :: es 3 :: es 2 :: ts 0 :: es 7 :: es 6 :: es 5 ::
        ts 1 :: es 8 :: ts 2 :: ts 3 :: rest).Perm pool := by
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h1)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h2)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h3)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h4)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h5)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h6)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h7)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h8)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h9)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h10)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h11)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h12)
      exact takeEntry_perm h13
    have hreord : ([es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, es 8, ts 0, ts 1, ts 2,
        ts 3]).Perm
        [es 1, es 0, es 4, es 3, es 2, ts 0, es 7, es 6, es 5, ts 1, es 8, ts 2, ts 3] := by
      refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
      have h234 : [es 2, es 3, es 4].Perm [es 4, es 3, es 2] :=
        (List.reverse_perm [es 2, es 3, es 4]).symm
      have h5678t : [es 5, es 6, es 7, es 8, ts 0, ts 1].Perm [ts 0, es 7, es 6, es 5, ts 1, es 8] := by
        refine (List.perm_middle (l₁ := [es 5, es 6, es 7, es 8]) (l₂ := [ts 1])).trans ?_
        refine List.Perm.cons _ ?_
        have h567 : [es 5, es 6, es 7].Perm [es 7, es 6, es 5] :=
          (List.reverse_perm [es 5, es 6, es 7]).symm
        exact h567.append (List.Perm.swap (ts 1) (es 8) [])
      have hmid : ([es 2, es 3, es 4] ++ [es 5, es 6, es 7, es 8, ts 0, ts 1] ++ [ts 2, ts 3]).Perm
          ([es 4, es 3, es 2] ++ [ts 0, es 7, es 6, es 5, ts 1, es 8] ++ [ts 2, ts 3]) :=
        (h234.append h5678t).append_right _
      simpa using hmid
    exact (hreord.append_right rest).trans hcomb
  | w2Opt9 =>
    obtain ⟨j0, p1, j2, p2, j1, p3, j5, p4, j4, p5, j3, p6, rt0, p7, j7, p8, j6, p9,
      j8, p10, rt1, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ :=
      tagH256PoolRun_w2_eq_some_iff.mp h
    have hcomb : (es 0 :: es 2 :: es 1 :: es 5 :: es 4 :: es 3 :: ts 0 :: es 7 :: es 6 ::
        es 8 :: ts 1 :: ts 2 :: ts 3 :: rest).Perm pool := by
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h1)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h2)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h3)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h4)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h5)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h6)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h7)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h8)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h9)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h10)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h11)
      refine (List.Perm.cons _ ?_).trans (takeEntry_perm h12)
      exact takeEntry_perm h13
    have hreord : ([es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, es 8, ts 0, ts 1, ts 2,
        ts 3]).Perm
        [es 0, es 2, es 1, es 5, es 4, es 3, ts 0, es 7, es 6, es 8, ts 1, ts 2, ts 3] := by
      refine List.Perm.cons _ ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ ?_)))
      have h345 : [es 3, es 4, es 5].Perm [es 5, es 4, es 3] :=
        (List.reverse_perm [es 3, es 4, es 5]).symm
      have h678t : [es 6, es 7, es 8, ts 0].Perm [ts 0, es 7, es 6, es 8] := by
        refine (List.perm_middle (l₁ := [es 6, es 7, es 8]) (l₂ := [])).trans ?_
        exact List.Perm.cons _ (List.Perm.swap _ _ _)
      have hmid : ([es 3, es 4, es 5] ++ [es 6, es 7, es 8, ts 0] ++ [ts 1, ts 2, ts 3]).Perm
          ([es 5, es 4, es 3] ++ [ts 0, es 7, es 6, es 8] ++ [ts 1, ts 2, ts 3]) :=
        (h345.append h678t).append_right _
      simpa using hmid
    exact (hreord.append_right rest).trans hcomb

/-- An accepted run removes 13 commitments: `pool.length - 13` remain (`78` for `N = 91`). -/
theorem tagH256PoolRun_length {sched : TagH256Schedule} {pool : List α} {es : Fin 9 → α}
    {ts : Fin 4 → α} {w : Fin 9 → ℕ} {rest : List α}
    (h : tagH256PoolRun sched pool es ts = some (w, rest)) :
    rest.length = pool.length - 13 := by
  have hlen := (tagH256PoolRun_perm h).length_eq
  simp only [List.length_append, List.length_ofFn] at hlen
  omega

/-- **Depth-driven rule implies the check (forward)** for both schedules. -/
theorem tagH256PoolRun_of_depth {sched : TagH256Schedule} {pool : List α} (hnd : pool.Nodup)
    {w : Fin 9 → ℕ} {es : Fin 9 → α} {ts : Fin 4 → α} {rest : List α}
    (h : tagH256PoolRunDepth sched pool w = some (es, ts, rest)) :
    tagH256PoolRun sched pool es ts = some (w, rest) := by
  cases sched with
  | w1a =>
    unfold tagH256PoolRunDepth at h
    obtain ⟨⟨e1, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e0, p2⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e4, p3⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e3, p4⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e2, p5⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t0, p6⟩, ht0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e7, p7⟩, h7, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e6, p8⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e5, p9⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t1, p10⟩, ht1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e8, p11⟩, h8, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t2, p12⟩, ht2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t3, r⟩, ht3, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨n1, k1, d1⟩ := takeEntry_of_takeAtIdx hnd h1
    obtain ⟨n0, k0, d0⟩ := takeEntry_of_takeAtIdx d1 h0
    obtain ⟨n4, k4, d4⟩ := takeEntry_of_takeAtIdx d0 h4
    obtain ⟨n3, k3, d3⟩ := takeEntry_of_takeAtIdx d4 h3
    obtain ⟨n2, k2, d2⟩ := takeEntry_of_takeAtIdx d3 h2
    obtain ⟨nt0, kt0, dt0⟩ := takeEntry_of_takeAtIdx d2 ht0
    obtain ⟨n7, k7, d7⟩ := takeEntry_of_takeAtIdx dt0 h7
    obtain ⟨n6, k6, d6⟩ := takeEntry_of_takeAtIdx d7 h6
    obtain ⟨n5, k5, d5⟩ := takeEntry_of_takeAtIdx d6 h5
    obtain ⟨nt1, kt1, dt1⟩ := takeEntry_of_takeAtIdx d5 ht1
    obtain ⟨n8, k8, d8⟩ := takeEntry_of_takeAtIdx dt1 h8
    obtain ⟨nt2, kt2, dt2⟩ := takeEntry_of_takeAtIdx d8 ht2
    obtain ⟨nt3, kt3, -⟩ := takeEntry_of_takeAtIdx dt2 ht3
    have hnn : ∀ ℓ : Fin 9, 0 ≤ tagH256Depth .w1a w ℓ := by
      intro ℓ; fin_cases ℓ <;> assumption
    have hw : tagH256Numbers .w1a ![(tagH256Depth .w1a w 0).toNat, (tagH256Depth .w1a w 1).toNat,
        (tagH256Depth .w1a w 2).toNat, (tagH256Depth .w1a w 3).toNat, (tagH256Depth .w1a w 4).toNat,
        (tagH256Depth .w1a w 5).toNat, (tagH256Depth .w1a w 6).toNat, (tagH256Depth .w1a w 7).toNat,
        (tagH256Depth .w1a w 8).toNat] = w := by
      funext ℓ
      have hℓ := hnn ℓ
      fin_cases ℓ <;> dsimp [tagH256Numbers, tagH256Depth, tagH256Above] at hℓ ⊢ <;> omega
    refine tagH256PoolRun_w1a_eq_some_iff.mpr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, k1, k0, k4, k3, k2, kt0, k7, k6, k5, kt1, k8, kt2, kt3, hw.symm,
      ?_, ?_, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg nt0]
    · rw [Int.toNat_of_nonneg nt1]
    · rw [Int.toNat_of_nonneg nt2]
    · rw [Int.toNat_of_nonneg nt3]
  | w2Opt9 =>
    unfold tagH256PoolRunDepth at h
    obtain ⟨⟨e0, p1⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e2, p2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e1, p3⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e5, p4⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e4, p5⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e3, p6⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t0, p7⟩, ht0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e7, p8⟩, h7, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e6, p9⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e8, p10⟩, h8, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t1, p11⟩, ht1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t2, p12⟩, ht2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t3, r⟩, ht3, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨n0, k0, d0⟩ := takeEntry_of_takeAtIdx hnd h0
    obtain ⟨n2, k2, d2⟩ := takeEntry_of_takeAtIdx d0 h2
    obtain ⟨n1, k1, d1⟩ := takeEntry_of_takeAtIdx d2 h1
    obtain ⟨n5, k5, d5⟩ := takeEntry_of_takeAtIdx d1 h5
    obtain ⟨n4, k4, d4⟩ := takeEntry_of_takeAtIdx d5 h4
    obtain ⟨n3, k3, d3⟩ := takeEntry_of_takeAtIdx d4 h3
    obtain ⟨nt0, kt0, dt0⟩ := takeEntry_of_takeAtIdx d3 ht0
    obtain ⟨n7, k7, d7⟩ := takeEntry_of_takeAtIdx dt0 h7
    obtain ⟨n6, k6, d6⟩ := takeEntry_of_takeAtIdx d7 h6
    obtain ⟨n8, k8, d8⟩ := takeEntry_of_takeAtIdx d6 h8
    obtain ⟨nt1, kt1, dt1⟩ := takeEntry_of_takeAtIdx d8 ht1
    obtain ⟨nt2, kt2, dt2⟩ := takeEntry_of_takeAtIdx dt1 ht2
    obtain ⟨nt3, kt3, -⟩ := takeEntry_of_takeAtIdx dt2 ht3
    have hnn : ∀ ℓ : Fin 9, 0 ≤ tagH256Depth .w2Opt9 w ℓ := by
      intro ℓ; fin_cases ℓ <;> assumption
    have hw : tagH256Numbers .w2Opt9 ![(tagH256Depth .w2Opt9 w 0).toNat,
        (tagH256Depth .w2Opt9 w 1).toNat, (tagH256Depth .w2Opt9 w 2).toNat,
        (tagH256Depth .w2Opt9 w 3).toNat, (tagH256Depth .w2Opt9 w 4).toNat,
        (tagH256Depth .w2Opt9 w 5).toNat, (tagH256Depth .w2Opt9 w 6).toNat,
        (tagH256Depth .w2Opt9 w 7).toNat, (tagH256Depth .w2Opt9 w 8).toNat] = w := by
      funext ℓ
      have hℓ := hnn ℓ
      fin_cases ℓ <;> dsimp [tagH256Numbers, tagH256Depth, tagH256Above] at hℓ ⊢ <;> omega
    refine tagH256PoolRun_w2_eq_some_iff.mpr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, k0, k2, k1, k5, k4, k3, kt0, k7, k6, k8, kt1, kt2, kt3, hw.symm,
      ?_, ?_, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg nt0]
    · rw [Int.toNat_of_nonneg nt1]
    · rw [Int.toNat_of_nonneg nt2]
    · rw [Int.toNat_of_nonneg nt3]

/-- **The check implies the depth-driven rule (converse)** for both schedules. -/
theorem tagH256PoolRunDepth_of_tagH256PoolRun {sched : TagH256Schedule} {pool : List α}
    {es : Fin 9 → α} {ts : Fin 4 → α} {w : Fin 9 → ℕ} {rest : List α}
    (h : tagH256PoolRun sched pool es ts = some (w, rest)) :
    tagH256PoolRunDepth sched pool w = some (es, ts, rest) := by
  have hes : ![es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, es 8] = es := by
    funext i; fin_cases i <;> rfl
  have hts : ![ts 0, ts 1, ts 2, ts 3] = ts := by
    funext i; fin_cases i <;> rfl
  cases sched with
  | w1a =>
    obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
      rt1, p10, j8, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, c0, c1, c2, c3⟩ :=
      tagH256PoolRun_w1a_eq_some_iff.mp h
    have hd : ∀ ℓ : Fin 9, tagH256Depth .w1a (tagH256Numbers .w1a ![j0, j1, j2, j3, j4, j5, j6, j7, j8]) ℓ
        = ((![j0, j1, j2, j3, j4, j5, j6, j7, j8] ℓ : ℕ) : ℤ) := by
      intro ℓ; simp [tagH256Depth, tagH256Numbers]
    unfold tagH256PoolRunDepth
    rw [hd 1]; change (takeAtIdx pool (j1 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h1, Option.bind_some, hd 0]; change (takeAtIdx p1 (j0 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h2, Option.bind_some, hd 4]; change (takeAtIdx p2 (j4 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h3, Option.bind_some, hd 3]; change (takeAtIdx p3 (j3 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h4, Option.bind_some, hd 2]; change (takeAtIdx p4 (j2 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h5, Option.bind_some, ← c0,
      takeAtIdx_of_takeEntry h6, Option.bind_some, hd 7]; change (takeAtIdx p6 (j7 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h7, Option.bind_some, hd 6]; change (takeAtIdx p7 (j6 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h8, Option.bind_some, hd 5]; change (takeAtIdx p8 (j5 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h9, Option.bind_some, ← c1,
      takeAtIdx_of_takeEntry h10, Option.bind_some, hd 8]; change (takeAtIdx p10 (j8 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h11, Option.bind_some, ← c2,
      takeAtIdx_of_takeEntry h12, Option.bind_some, ← c3,
      takeAtIdx_of_takeEntry h13, Option.map_some, hes, hts]
  | w2Opt9 =>
    obtain ⟨j0, p1, j2, p2, j1, p3, j5, p4, j4, p5, j3, p6, rt0, p7, j7, p8, j6, p9,
      j8, p10, rt1, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, c0, c1, c2, c3⟩ :=
      tagH256PoolRun_w2_eq_some_iff.mp h
    have hd : ∀ ℓ : Fin 9, tagH256Depth .w2Opt9 (tagH256Numbers .w2Opt9 ![j0, j1, j2, j3, j4, j5, j6, j7, j8]) ℓ
        = ((![j0, j1, j2, j3, j4, j5, j6, j7, j8] ℓ : ℕ) : ℤ) := by
      intro ℓ; simp [tagH256Depth, tagH256Numbers]
    unfold tagH256PoolRunDepth
    rw [hd 0]; change (takeAtIdx pool (j0 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h1, Option.bind_some, hd 2]; change (takeAtIdx p1 (j2 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h2, Option.bind_some, hd 1]; change (takeAtIdx p2 (j1 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h3, Option.bind_some, hd 5]; change (takeAtIdx p3 (j5 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h4, Option.bind_some, hd 4]; change (takeAtIdx p4 (j4 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h5, Option.bind_some, hd 3]; change (takeAtIdx p5 (j3 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h6, Option.bind_some, ← c0,
      takeAtIdx_of_takeEntry h7, Option.bind_some, hd 7]; change (takeAtIdx p7 (j7 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h8, Option.bind_some, hd 6]; change (takeAtIdx p8 (j6 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h9, Option.bind_some, hd 8]; change (takeAtIdx p9 (j8 : ℤ)).bind _ = _
    rw [takeAtIdx_of_takeEntry h10, Option.bind_some, ← c1,
      takeAtIdx_of_takeEntry h11, Option.bind_some, ← c2,
      takeAtIdx_of_takeEntry h12, Option.bind_some, ← c3,
      takeAtIdx_of_takeEntry h13, Option.map_some, hes, hts]

/-- **Equivalence with deterministic `tagH256Eval` (forward).** -/
theorem tagH256PoolRun_of_eval {sched : TagH256Schedule} {pool : List α} (hnd : pool.Nodup)
    {es : Fin 9 → α} {ts : Fin 4 → α} {w : Fin 9 → ℕ} {rest : List α}
    (h : tagH256Eval sched pool es = some (ts, w, rest)) :
    tagH256PoolRun sched pool es ts = some (w, rest) := by
  cases sched with
  | w1a =>
    unfold tagH256Eval at h
    obtain ⟨⟨j1, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j0, p2⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j4, p3⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j3, p4⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j2, p5⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨t0, p6⟩, ht0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j7, p7⟩, h7, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j6, p8⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j5, p9⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨t1, p10⟩, ht1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j8, p11⟩, h8, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨t2, p12⟩, ht2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t3, r⟩, ht3, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
    have d1 := nodup_of_takeEntry hnd h1
    have d0 := nodup_of_takeEntry d1 h0
    have d4 := nodup_of_takeEntry d0 h4
    have d3 := nodup_of_takeEntry d4 h3
    have d2 := nodup_of_takeEntry d3 h2
    obtain ⟨nt0, kt0, dt0⟩ := takeEntry_of_takeAtIdx d2 ht0
    have d7 := nodup_of_takeEntry dt0 h7
    have d6 := nodup_of_takeEntry d7 h6
    have d5 := nodup_of_takeEntry d6 h5
    obtain ⟨nt1, kt1, dt1⟩ := takeEntry_of_takeAtIdx d5 ht1
    have d8 := nodup_of_takeEntry dt1 h8
    obtain ⟨nt2, kt2, dt2⟩ := takeEntry_of_takeAtIdx d8 ht2
    obtain ⟨nt3, kt3, -⟩ := takeEntry_of_takeAtIdx dt2 ht3
    have hw : tagH256Numbers .w1a ![j0, j1, j2, j3, j4, j5, j6, j7, j8] =
        ![j0 + 2, j1 + 3, j2 + 4, j3 + 5, j4 + 6, j5 + 5, j6 + 6, j7 + 7, j8 + 2] := by
      funext ℓ; fin_cases ℓ <;> rfl
    refine tagH256PoolRun_w1a_eq_some_iff.mpr ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, _, p6,
      j7, p7, j6, p8, j5, p9, _, p10, j8, p11, _, p12, _,
      h1, h0, h4, h3, h2, kt0, h7, h6, h5, kt1, h8, kt2, kt3, hw.symm, ?_, ?_, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg nt0]; rfl
    · rw [Int.toNat_of_nonneg nt1]; rfl
    · rw [Int.toNat_of_nonneg nt2]; rfl
    · rw [Int.toNat_of_nonneg nt3]; rfl
  | w2Opt9 =>
    unfold tagH256Eval at h
    obtain ⟨⟨j0, p1⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j2, p2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j1, p3⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j5, p4⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j4, p5⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j3, p6⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨t0, p7⟩, ht0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j7, p8⟩, h7, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j6, p9⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j8, p10⟩, h8, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨t1, p11⟩, ht1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t2, p12⟩, ht2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t3, r⟩, ht3, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
    have d0 := nodup_of_takeEntry hnd h0
    have d2 := nodup_of_takeEntry d0 h2
    have d1 := nodup_of_takeEntry d2 h1
    have d5 := nodup_of_takeEntry d1 h5
    have d4 := nodup_of_takeEntry d5 h4
    have d3 := nodup_of_takeEntry d4 h3
    obtain ⟨nt0, kt0, dt0⟩ := takeEntry_of_takeAtIdx d3 ht0
    have d7 := nodup_of_takeEntry dt0 h7
    have d6 := nodup_of_takeEntry d7 h6
    have d8 := nodup_of_takeEntry d6 h8
    obtain ⟨nt1, kt1, dt1⟩ := takeEntry_of_takeAtIdx d8 ht1
    obtain ⟨nt2, kt2, dt2⟩ := takeEntry_of_takeAtIdx dt1 ht2
    obtain ⟨nt3, kt3, -⟩ := takeEntry_of_takeAtIdx dt2 ht3
    have hw : tagH256Numbers .w2Opt9 ![j0, j1, j2, j3, j4, j5, j6, j7, j8] =
        ![j0, j1 + 2, j2 + 3, j3 + 4, j4 + 5, j5 + 6, j6 + 4, j7 + 5, j8 + 3] := by
      funext ℓ; fin_cases ℓ <;> simp [tagH256Numbers, tagH256Above]
    refine tagH256PoolRun_w2_eq_some_iff.mpr ⟨j0, p1, j2, p2, j1, p3, j5, p4, j4, p5, j3, p6,
      _, p7, j7, p8, j6, p9, j8, p10, _, p11, _, p12, _,
      h0, h2, h1, h5, h4, h3, kt0, h7, h6, h8, kt1, kt2, kt3, hw.symm, ?_, ?_, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg nt0]; rfl
    · rw [Int.toNat_of_nonneg nt1]; rfl
    · rw [Int.toNat_of_nonneg nt2]; rfl
    · rw [Int.toNat_of_nonneg nt3]; rfl

/-- **Equivalence with deterministic `tagH256Eval` (converse).** -/
theorem tagH256Eval_of_tagH256PoolRun {sched : TagH256Schedule} {pool : List α} {es : Fin 9 → α}
    {ts : Fin 4 → α} {w : Fin 9 → ℕ} {rest : List α}
    (h : tagH256PoolRun sched pool es ts = some (w, rest)) :
    tagH256Eval sched pool es = some (ts, w, rest) := by
  have hts : ![ts 0, ts 1, ts 2, ts 3] = ts := by funext i; fin_cases i <;> rfl
  cases sched with
  | w1a =>
    obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
      rt1, p10, j8, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, c0, c1, c2, c3⟩ :=
      tagH256PoolRun_w1a_eq_some_iff.mp h
    have hw : ![j0 + 2, j1 + 3, j2 + 4, j3 + 5, j4 + 6, j5 + 5, j6 + 6, j7 + 7, j8 + 2] =
        tagH256Numbers .w1a ![j0, j1, j2, j3, j4, j5, j6, j7, j8] := by
      funext ℓ; fin_cases ℓ <;> rfl
    simp only [tagH256Join0, tagH256Join1, tagH256Join2, tagH256Join3, tagH256Numbers, tagH256Above,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2 c3
    unfold tagH256Eval
    rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
      h5, Option.bind_some]
    dsimp only
    rw [← c0, takeAtIdx_of_takeEntry h6, Option.bind_some,
      h7, Option.bind_some, h8, Option.bind_some, h9, Option.bind_some]
    dsimp only
    rw [← c1, takeAtIdx_of_takeEntry h10, Option.bind_some, h11, Option.bind_some]
    dsimp only
    rw [← c2, takeAtIdx_of_takeEntry h12, Option.bind_some,
      ← c3, takeAtIdx_of_takeEntry h13, Option.map_some, hts, hw]
  | w2Opt9 =>
    obtain ⟨j0, p1, j2, p2, j1, p3, j5, p4, j4, p5, j3, p6, rt0, p7, j7, p8, j6, p9,
      j8, p10, rt1, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, c0, c1, c2, c3⟩ :=
      tagH256PoolRun_w2_eq_some_iff.mp h
    have hw : ![j0, j1 + 2, j2 + 3, j3 + 4, j4 + 5, j5 + 6, j6 + 4, j7 + 5, j8 + 3] =
        tagH256Numbers .w2Opt9 ![j0, j1, j2, j3, j4, j5, j6, j7, j8] := by
      funext ℓ; fin_cases ℓ <;> simp [tagH256Numbers, tagH256Above]
    simp only [tagH256Join0, tagH256Join1, tagH256Join2, tagH256Join3, tagH256Numbers, tagH256Above,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2 c3
    unfold tagH256Eval
    rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
      h5, Option.bind_some, h6, Option.bind_some]
    dsimp only
    rw [← c0, takeAtIdx_of_takeEntry h7, Option.bind_some,
      h8, Option.bind_some, h9, Option.bind_some, h10, Option.bind_some]
    dsimp only
    rw [← c1, takeAtIdx_of_takeEntry h11, Option.bind_some,
      ← c2, takeAtIdx_of_takeEntry h12, Option.bind_some,
      ← c3, takeAtIdx_of_takeEntry h13, Option.map_some, hts, hw]

/-- **Post-tag determinism.** For fixed schedule and openings `es`, the four tags `ts`, witness
numbers `w`, and surviving pool `rest` are uniquely determined. -/
theorem tagH256PoolRun_tags_unique {sched : TagH256Schedule} {pool : List α} {es : Fin 9 → α}
    {ts ts' : Fin 4 → α} {w w' : Fin 9 → ℕ} {rest rest' : List α}
    (h1 : tagH256PoolRun sched pool es ts = some (w, rest))
    (h2 : tagH256PoolRun sched pool es ts' = some (w', rest')) :
    ts = ts' ∧ w = w' ∧ rest = rest' := by
  have e1 := tagH256Eval_of_tagH256PoolRun h1
  have e2 := tagH256Eval_of_tagH256PoolRun h2
  rw [e1] at e2
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
  exact ⟨rfl, rfl, rfl⟩

/-- **1-byte `CScriptNum` bound for both schedules.** On a pool of `n` commitments, every witness
number satisfies `w ℓ ≤ n + 3` (`≤ 94 < 128` for `n = 91`), so it always fits in a single-byte
Bitcoin Script number. -/
theorem tagH256PoolRun_numbers_le {sched : TagH256Schedule} {pool : List α} {es : Fin 9 → α}
    {ts : Fin 4 → α} {w : Fin 9 → ℕ} {rest : List α}
    (h : tagH256PoolRun sched pool es ts = some (w, rest)) (ℓ : Fin 9) :
    w ℓ ≤ pool.length + 3 := by
  cases sched with
  | w1a =>
    obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
      rt1, p10, j8, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, -⟩ :=
      tagH256PoolRun_w1a_eq_some_iff.mp h
    have := takeEntry_lt h1; have := takeEntry_lt h2; have := takeEntry_lt h3
    have := takeEntry_lt h4; have := takeEntry_lt h5; have := takeEntry_lt h6
    have := takeEntry_lt h7; have := takeEntry_lt h8; have := takeEntry_lt h9
    have := takeEntry_lt h10; have := takeEntry_lt h11
    fin_cases ℓ <;> simp [tagH256Numbers, tagH256Above] <;> omega
  | w2Opt9 =>
    obtain ⟨j0, p1, j2, p2, j1, p3, j5, p4, j4, p5, j3, p6, rt0, p7, j7, p8, j6, p9,
      j8, p10, rt1, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, -⟩ :=
      tagH256PoolRun_w2_eq_some_iff.mp h
    have := takeEntry_lt h1; have := takeEntry_lt h2; have := takeEntry_lt h3
    have := takeEntry_lt h4; have := takeEntry_lt h5; have := takeEntry_lt h6
    have := takeEntry_lt h7; have := takeEntry_lt h8; have := takeEntry_lt h9
    have := takeEntry_lt h10
    fin_cases ℓ <;> simp [tagH256Numbers, tagH256Above] <;> omega

end TagH256PoolRule


/-! ### Disclosure properties and arrangements -/

section TagH256Disclosure

variable {sched : TagH256Schedule} {N : ℕ} {es : Fin 9 → Fin N} {ts : Fin 4 → Fin N}

/-- The schedule's pool rule accepts openings `es` and tags `ts` on the full pool `0, …, N - 1`. -/
def TagH256Accepts (sched : TagH256Schedule) (N : ℕ) (es : Fin 9 → Fin N) (ts : Fin 4 → Fin N) :
    Prop :=
  (tagH256PoolRun sched (List.finRange N) es ts).isSome

instance (sched : TagH256Schedule) (N : ℕ) (es : Fin 9 → Fin N) (ts : Fin 4 → Fin N) :
    Decidable (TagH256Accepts sched N es ts) := by
  unfold TagH256Accepts; infer_instance

theorem tagH256Accepts_iff :
    TagH256Accepts sched N es ts ↔
      ∃ w rest, tagH256PoolRun sched (List.finRange N) es ts = some (w, rest) := by
  unfold TagH256Accepts
  constructor
  · intro h
    obtain ⟨⟨w, rest⟩, hw⟩ := Option.isSome_iff_exists.mp h
    exact ⟨w, rest, hw⟩
  · rintro ⟨w, rest, h⟩
    rw [h]; rfl

theorem tagH256Accepts_tags_unique {ts' : Fin 4 → Fin N}
    (h1 : TagH256Accepts sched N es ts) (h2 : TagH256Accepts sched N es ts') : ts = ts' := by
  obtain ⟨w, rest, hr1⟩ := tagH256Accepts_iff.mp h1
  obtain ⟨w', rest', hr2⟩ := tagH256Accepts_iff.mp h2
  exact (tagH256PoolRun_tags_unique hr1 hr2).1

theorem nodup_of_tagH256Accepts (h : TagH256Accepts sched N es ts) :
    (List.ofFn es ++ List.ofFn ts).Nodup := by
  obtain ⟨w, rest, hrun⟩ := tagH256Accepts_iff.mp h
  have hnd := (tagH256PoolRun_perm hrun).nodup_iff.mpr (List.nodup_finRange N)
  exact (List.nodup_append.mp hnd).1

theorem injective_of_tagH256Accepts (h : TagH256Accepts sched N es ts) : Function.Injective es :=
  List.nodup_ofFn.mp (List.nodup_append.mp (nodup_of_tagH256Accepts h)).1

theorem injective_tags_of_tagH256Accepts (h : TagH256Accepts sched N es ts) : Function.Injective ts :=
  List.nodup_ofFn.mp (List.nodup_append.mp (nodup_of_tagH256Accepts h)).2.1

theorem disjoint_of_tagH256Accepts (h : TagH256Accepts sched N es ts) :
    Disjoint (univ.image es) (univ.image ts) := by
  have hnd := List.nodup_append.mp (nodup_of_tagH256Accepts h)
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  obtain ⟨k, -, hk⟩ := mem_image.mp hb
  exact hnd.2.2 (es i) (List.mem_ofFn.mpr ⟨i, rfl⟩) (es i) (List.mem_ofFn.mpr ⟨k, hk⟩) rfl

theorem card_gates_of_tagH256Accepts (h : TagH256Accepts sched N es ts) :
    (univ.image es).card = 9 := by
  rw [card_image_of_injective _ (injective_of_tagH256Accepts h), card_univ, Fintype.card_fin]

theorem card_tags_of_tagH256Accepts (h : TagH256Accepts sched N es ts) :
    (univ.image ts).card = 4 := by
  rw [card_image_of_injective _ (injective_tags_of_tagH256Accepts h), card_univ, Fintype.card_fin]

theorem card_used_of_tagH256Accepts (h : TagH256Accepts sched N es ts) :
    (univ.image es ∪ univ.image ts).card = 13 := by
  rw [card_union_of_disjoint (disjoint_of_tagH256Accepts h), card_gates_of_tagH256Accepts h,
    card_tags_of_tagH256Accepts h]

theorem rest_length_of_tagH256Accepts {w : Fin 9 → ℕ} {rest : List (Fin N)}
    (h : tagH256PoolRun sched (List.finRange N) es ts = some (w, rest)) :
    rest.length = N - 13 := by
  rw [tagH256PoolRun_length h, List.length_finRange]

/-- On the 91-commitment pool every witness number is at most `94 < 128` (1-byte `CScriptNum`). -/
theorem tagH256_91_numbers_le {es : Fin 9 → Fin 91} {ts : Fin 4 → Fin 91} {w : Fin 9 → ℕ}
    {rest : List (Fin 91)} (h : tagH256PoolRun sched (List.finRange 91) es ts = some (w, rest))
    (ℓ : Fin 9) : w ℓ ≤ 94 ∧ w ℓ < 128 := by
  have := tagH256PoolRun_numbers_le h ℓ
  rw [List.length_finRange] at this
  exact ⟨this, by omega⟩

/-- **An arrangement of a disclosure `(G, Tg)`** under `sched`: an injective order `f` of the nine
disclosed openings and an injective aim `g` of the four disclosed tags accepted by `sched`. -/
def IsTagH256Arrangement (sched : TagH256Schedule) (N : ℕ) (G Tg : Finset (Fin N))
    (f : Fin 9 → Fin N) (g : Fin 4 → Fin N) : Prop :=
  Function.Injective f ∧ univ.image f = G ∧ Function.Injective g ∧ (∀ k, g k ∈ Tg) ∧
    TagH256Accepts sched N f g

instance (sched : TagH256Schedule) (N : ℕ) (G Tg : Finset (Fin N))
    (f : Fin 9 → Fin N) (g : Fin 4 → Fin N) :
    Decidable (IsTagH256Arrangement sched N G Tg f g) := by
  unfold IsTagH256Arrangement; infer_instance

/-- Number of accepted arrangements `(f, g)` of `(G, Tg)` under `sched`. -/
def tagH256ArrangementCount (sched : TagH256Schedule) (N : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun p : (Fin 9 → Fin N) × (Fin 4 → Fin N) =>
    IsTagH256Arrangement sched N G Tg p.1 p.2).card

/-- Number of orders `f` of openings for which some tag vector `g` is accepted. -/
def tagH256OrderCount (sched : TagH256Schedule) (N : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun f : Fin 9 → Fin N => ∃ g, IsTagH256Arrangement sched N G Tg f g).card

/-- **Exact equality between orders and pairs** for both schedules. -/
theorem tagH256OrderCount_eq (sched : TagH256Schedule) (G Tg : Finset (Fin N)) :
    tagH256OrderCount sched N G Tg = tagH256ArrangementCount sched N G Tg := by
  unfold tagH256OrderCount tagH256ArrangementCount
  have himg : (univ.filter fun f : Fin 9 → Fin N => ∃ g, IsTagH256Arrangement sched N G Tg f g)
      = (univ.filter fun p : (Fin 9 → Fin N) × (Fin 4 → Fin N) =>
          IsTagH256Arrangement sched N G Tg p.1 p.2).image Prod.fst := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists, exists_and_right,
      exists_eq_right]
  rw [himg]
  exact card_image_of_injOn (by
    rintro ⟨f1, g1⟩ h1 ⟨f2, g2⟩ h2 hfeq
    dsimp only at hfeq
    subst hfeq
    have ha1 := (mem_filter.mp h1).2.2.2.2.2
    have ha2 := (mem_filter.mp h2).2.2.2.2.2
    exact Prod.ext rfl (tagH256Accepts_tags_unique ha1 ha2))

theorem isTagH256Arrangement_self (h : TagH256Accepts sched N es ts) :
    IsTagH256Arrangement sched N (univ.image es) (univ.image ts) es ts :=
  ⟨injective_of_tagH256Accepts h, rfl, injective_tags_of_tagH256Accepts h,
    fun k => mem_image_of_mem ts (mem_univ k), h⟩

theorem one_le_tagH256ArrangementCount (h : TagH256Accepts sched N es ts) :
    1 ≤ tagH256ArrangementCount sched N (univ.image es) (univ.image ts) :=
  card_pos.mpr ⟨(es, ts), mem_filter.mpr ⟨mem_univ _, isTagH256Arrangement_self h⟩⟩

/-- **Hashing opened scalars forward creates no extra arrangements** (`G ∪ Tg` admits the exact
same arrangements as `Tg`). -/
theorem isTagH256Arrangement_iff_union {G Tg : Finset (Fin N)} (f : Fin 9 → Fin N)
    (g : Fin 4 → Fin N) :
    IsTagH256Arrangement sched N G Tg f g ↔
      Function.Injective f ∧ univ.image f = G ∧ Function.Injective g ∧ (∀ k, g k ∈ G ∪ Tg) ∧
        TagH256Accepts sched N f g := by
  constructor
  · rintro ⟨hf, himg, hg, hT, hacc⟩
    exact ⟨hf, himg, hg, fun k => mem_union_right _ (hT k), hacc⟩
  · rintro ⟨hf, himg, hg, hT, hacc⟩
    refine ⟨hf, himg, hg, fun k => ?_, hacc⟩
    rcases mem_union.mp (hT k) with hG | hk
    · exact absurd (mem_image_of_mem g (mem_univ k))
        (disjoint_left.mp (disjoint_of_tagH256Accepts hacc) (himg ▸ hG))
    · exact hk

end TagH256Disclosure


/-! ### Closed forms and kernel-verified arrangement searches for `W1a` and `W2-Opt9` -/

section TagH256ClosedAndSearch

/-- Removing one additional entry `y` changes `nIdx R x` by `0` or `1` (downward). -/
theorem nIdx_cons_eq (y : ℕ) (R : List ℕ) (x : ℕ) :
    nIdx (y :: R) x = nIdx R x ∨ nIdx (y :: R) x + 1 = nIdx R x := by
  unfold nIdx
  rw [List.filter_cons]
  split_ifs with hy
  · simp only [List.length_cons]
    by_cases hle : (R.filter (· < x)).length < x
    · right; omega
    · left; omega
  · left; rfl

theorem nIdx_cons_bounds (y : ℕ) (R : List ℕ) (x : ℕ) :
    nIdx (y :: R) x ≤ nIdx R x ∧ nIdx R x ≤ nIdx (y :: R) x + 1 := by
  rcases nIdx_cons_eq y R x with h | h <;> omega

/-- Closed form of an accepted `W1a` run on values `a : Fin 9 → ℕ`, `b : Fin 4 → ℕ`. -/
def TagH256ClosedW1a (a : Fin 9 → ℕ) (b : Fin 4 → ℕ) : Prop :=
  a 0 ∉ [a 1] ∧
  a 4 ∉ [a 0, a 1] ∧
  a 3 ∉ [a 4, a 0, a 1] ∧
  a 2 ∉ [a 3, a 4, a 0, a 1] ∧
  b 0 ∉ [a 2, a 3, a 4, a 0, a 1] ∧
  a 7 ∉ [b 0, a 2, a 3, a 4, a 0, a 1] ∧
  a 6 ∉ [a 7, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  a 5 ∉ [a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  b 1 ∉ [a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  a 8 ∉ [b 1, a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  b 2 ∉ [a 8, b 1, a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  b 3 ∉ [b 2, a 8, b 1, a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  -- tag 0: `rt0 = w_4 - 3 = r_4 + 3`
  nIdx [a 2, a 3, a 4, a 0, a 1] (b 0) = nIdx [a 0, a 1] (a 4) + 3 ∧
  -- tag 1: `rt1 + (r_6 + 6) + 2 = (r_5 + 5) + (r_7 + 7)`
  nIdx [a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] (b 1)
      + (nIdx [a 7, b 0, a 2, a 3, a 4, a 0, a 1] (a 6) + 6) + 2
    = (nIdx [a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] (a 5) + 5)
      + (nIdx [b 0, a 2, a 3, a 4, a 0, a 1] (a 7) + 7) ∧
  -- tag 2: `rt2 + 1 = |w_2 - w_3|`
  nIdx [a 8, b 1, a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] (b 2) + 1
    = absDiff (nIdx [a 3, a 4, a 0, a 1] (a 2) + 4) (nIdx [a 4, a 0, a 1] (a 3) + 5) ∧
  -- tag 3: `rt3 = |w_0 - w_1|`
  nIdx [b 2, a 8, b 1, a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] (b 3)
    = absDiff (nIdx [a 1] (a 0) + 2) (a 1 + 3)

/-- Closed form of an accepted `W2-Opt9` run on values `a : Fin 9 → ℕ`, `b : Fin 4 → ℕ`. -/
def TagH256ClosedW2 (a : Fin 9 → ℕ) (b : Fin 4 → ℕ) : Prop :=
  a 2 ∉ [a 0] ∧
  a 1 ∉ [a 2, a 0] ∧
  a 5 ∉ [a 1, a 2, a 0] ∧
  a 4 ∉ [a 5, a 1, a 2, a 0] ∧
  a 3 ∉ [a 4, a 5, a 1, a 2, a 0] ∧
  b 0 ∉ [a 3, a 4, a 5, a 1, a 2, a 0] ∧
  a 7 ∉ [b 0, a 3, a 4, a 5, a 1, a 2, a 0] ∧
  a 6 ∉ [a 7, b 0, a 3, a 4, a 5, a 1, a 2, a 0] ∧
  a 8 ∉ [a 6, a 7, b 0, a 3, a 4, a 5, a 1, a 2, a 0] ∧
  b 1 ∉ [a 8, a 6, a 7, b 0, a 3, a 4, a 5, a 1, a 2, a 0] ∧
  b 2 ∉ [b 1, a 8, a 6, a 7, b 0, a 3, a 4, a 5, a 1, a 2, a 0] ∧
  b 3 ∉ [b 2, b 1, a 8, a 6, a 7, b 0, a 3, a 4, a 5, a 1, a 2, a 0] ∧
  -- tag 0: `rt0 = w_5 - 3 = r_5 + 3`
  nIdx [a 3, a 4, a 5, a 1, a 2, a 0] (b 0) = nIdx [a 1, a 2, a 0] (a 5) + 3 ∧
  -- tag 1: `rt1 + 2 = |w_6 - w_7|`
  nIdx [a 8, a 6, a 7, b 0, a 3, a 4, a 5, a 1, a 2, a 0] (b 1) + 2
    = absDiff (nIdx [a 7, b 0, a 3, a 4, a 5, a 1, a 2, a 0] (a 6) + 4)
        (nIdx [b 0, a 3, a 4, a 5, a 1, a 2, a 0] (a 7) + 5) ∧
  -- tag 2: `rt2 + 1 = |w_3 - w_4|`
  nIdx [b 1, a 8, a 6, a 7, b 0, a 3, a 4, a 5, a 1, a 2, a 0] (b 2) + 1
    = absDiff (nIdx [a 4, a 5, a 1, a 2, a 0] (a 3) + 4) (nIdx [a 5, a 1, a 2, a 0] (a 4) + 5) ∧
  -- tag 3: `rt3 = |w_1 - w_2|`
  nIdx [b 2, b 1, a 8, a 6, a 7, b 0, a 3, a 4, a 5, a 1, a 2, a 0] (b 3)
    = absDiff (nIdx [a 2, a 0] (a 1) + 2) (nIdx [a 0] (a 2) + 3)

def TagH256Closed : TagH256Schedule → (Fin 9 → ℕ) → (Fin 4 → ℕ) → Prop
  | .w1a    => TagH256ClosedW1a
  | .w2Opt9 => TagH256ClosedW2

theorem tagH256Closed_of_run {sched : TagH256Schedule} {N : ℕ} {f : Fin 9 → Fin N}
    {g : Fin 4 → Fin N} {w : Fin 9 → ℕ} {rest : List (Fin N)}
    (h : tagH256PoolRun sched (List.finRange N) f g = some (w, rest)) :
    TagH256Closed sched (fun i => (f i).val) (fun k => (g k).val) := by
  cases sched with
  | w1a =>
    obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
      rt1, p10, j8, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, c0, c1, c2, c3⟩ :=
      tagH256PoolRun_w1a_eq_some_iff.mp h
    rw [← poolMinus_nil] at h1
    obtain ⟨-, rfl, rfl, d1⟩ := takeEntry_poolMinus List.nodup_nil h1
    obtain ⟨n2, rfl, rfl, d2⟩ := takeEntry_poolMinus d1 h2
    obtain ⟨n3, rfl, rfl, d3⟩ := takeEntry_poolMinus d2 h3
    obtain ⟨n4, rfl, rfl, d4⟩ := takeEntry_poolMinus d3 h4
    obtain ⟨n5, rfl, rfl, d5⟩ := takeEntry_poolMinus d4 h5
    obtain ⟨n6, rfl, rfl, d6⟩ := takeEntry_poolMinus d5 h6
    obtain ⟨n7, rfl, rfl, d7⟩ := takeEntry_poolMinus d6 h7
    obtain ⟨n8, rfl, rfl, d8⟩ := takeEntry_poolMinus d7 h8
    obtain ⟨n9, rfl, rfl, d9⟩ := takeEntry_poolMinus d8 h9
    obtain ⟨n10, rfl, rfl, d10⟩ := takeEntry_poolMinus d9 h10
    obtain ⟨n11, rfl, rfl, d11⟩ := takeEntry_poolMinus d10 h11
    obtain ⟨n12, rfl, rfl, d12⟩ := takeEntry_poolMinus d11 h12
    obtain ⟨n13, rfl, rfl, -⟩ := takeEntry_poolMinus d12 h13
    simp only [tagH256Join0, tagH256Join1, tagH256Join2, tagH256Join3, tagH256Numbers, tagH256Above,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, List.map_cons, List.map_nil]
      at c0 c1 c2 c3
    rw [natAbs_sub_eq_absDiff] at c2 c3
    unfold TagH256Closed TagH256ClosedW1a
    refine ⟨val_not_mem n2, val_not_mem n3, val_not_mem n4, val_not_mem n5, val_not_mem n6,
      val_not_mem n7, val_not_mem n8, val_not_mem n9, val_not_mem n10, val_not_mem n11,
      val_not_mem n12, val_not_mem n13, ?_, ?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      have e : nIdx [] (f 1).val = (f 1).val := by simp [nIdx]
      rw [e] at c3
      omega
  | w2Opt9 =>
    obtain ⟨j0, p1, j2, p2, j1, p3, j5, p4, j4, p5, j3, p6, rt0, p7, j7, p8, j6, p9,
      j8, p10, rt1, p11, rt2, p12, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, c0, c1, c2, c3⟩ :=
      tagH256PoolRun_w2_eq_some_iff.mp h
    rw [← poolMinus_nil] at h1
    obtain ⟨-, rfl, rfl, d1⟩ := takeEntry_poolMinus List.nodup_nil h1
    obtain ⟨n2, rfl, rfl, d2⟩ := takeEntry_poolMinus d1 h2
    obtain ⟨n3, rfl, rfl, d3⟩ := takeEntry_poolMinus d2 h3
    obtain ⟨n4, rfl, rfl, d4⟩ := takeEntry_poolMinus d3 h4
    obtain ⟨n5, rfl, rfl, d5⟩ := takeEntry_poolMinus d4 h5
    obtain ⟨n6, rfl, rfl, d6⟩ := takeEntry_poolMinus d5 h6
    obtain ⟨n7, rfl, rfl, d7⟩ := takeEntry_poolMinus d6 h7
    obtain ⟨n8, rfl, rfl, d8⟩ := takeEntry_poolMinus d7 h8
    obtain ⟨n9, rfl, rfl, d9⟩ := takeEntry_poolMinus d8 h9
    obtain ⟨n10, rfl, rfl, d10⟩ := takeEntry_poolMinus d9 h10
    obtain ⟨n11, rfl, rfl, d11⟩ := takeEntry_poolMinus d10 h11
    obtain ⟨n12, rfl, rfl, d12⟩ := takeEntry_poolMinus d11 h12
    obtain ⟨n13, rfl, rfl, -⟩ := takeEntry_poolMinus d12 h13
    simp only [tagH256Join0, tagH256Join1, tagH256Join2, tagH256Join3, tagH256Numbers, tagH256Above,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, List.map_cons, List.map_nil]
      at c0 c1 c2 c3
    rw [natAbs_sub_eq_absDiff] at c1 c2 c3
    unfold TagH256Closed TagH256ClosedW2
    refine ⟨val_not_mem n2, val_not_mem n3, val_not_mem n4, val_not_mem n5, val_not_mem n6,
      val_not_mem n7, val_not_mem n8, val_not_mem n9, val_not_mem n10, val_not_mem n11,
      val_not_mem n12, val_not_mem n13, ?_, ?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega

/-- Kernel-friendly pruned search over all `W1a` arrangements. -/
def tagH256SearchW1a (Gl Tl : List ℕ) (leaf : List ℕ → List ℕ → Bool) : Bool :=
  (Gl.sublistsLen 2).all fun E01 =>
  let Gl1 := Gl.filter fun x => !E01.contains x
  Gl1.all fun e4 => stepN E01 e4 fun r4 =>
  let R3 := e4 :: E01
  let Gl2 := Gl1.filter fun x => x != e4
  Tl.all fun t0 => stepN R3 t0 fun base0 =>
  (base0 < r4 + 3 || r4 + 5 < base0) ||
  (Gl2.sublistsLen 2).all fun E23 =>
  let R5 := E23 ++ R3
  stepN R5 t0 fun rt0 =>
  (rt0 != r4 + 3) ||
  let R6 := t0 :: R5
  let Gl3 := Gl2.filter fun x => !E23.contains x
  Gl3.all fun e7 => stepN R6 e7 fun r7 =>
  let R7 := e7 :: R6
  Gl3.all fun e6 => stepN R7 e6 fun r6 =>
  let R8 := e6 :: R7
  Gl3.all fun e5 => stepN R8 e5 fun r5 =>
  let R9 := e5 :: R8
  Tl.all fun t1 => stepN R9 t1 fun rt1 =>
  (rt1 + (r6 + 6) + 2 != (r5 + 5) + (r7 + 7)) ||
  let R10 := t1 :: R9
  Gl3.all fun e8 => stepN R10 e8 fun _ =>
  let R11 := e8 :: R10
  E23.all fun e3 => stepN R3 e3 fun r3 =>
  E23.all fun e2 => stepN (e3 :: R3) e2 fun r2 =>
  let tb := absDiff (r2 + 4) (r3 + 5)
  Tl.all fun t2 => stepN R11 t2 fun rt2 =>
  (rt2 + 1 != tb) ||
  let R12 := t2 :: R11
  E01.all fun e1 => stepN [] e1 fun r1 =>
  E01.all fun e0 => stepN [e1] e0 fun r0 =>
  let ta := absDiff (r0 + 2) (r1 + 3)
  Tl.all fun t3 => stepN R12 t3 fun rt3 =>
  (rt3 != ta) ||
  leaf [e0, e1, e2, e3, e4, e5, e6, e7, e8] [t0, t1, t2, t3]

/-- Kernel-friendly pruned search over all `W2-Opt9` arrangements. -/
def tagH256SearchW2 (Gl Tl : List ℕ) (leaf : List ℕ → List ℕ → Bool) : Bool :=
  Gl.all fun e0 =>
  let Gl0 := Gl.filter fun x => x != e0
  (Gl0.sublistsLen 2).all fun E12 =>
  let R3 := e0 :: E12
  let Gl1 := Gl0.filter fun x => !E12.contains x
  Gl1.all fun e5 => stepN R3 e5 fun r5 =>
  let R4 := e5 :: R3
  let Gl2 := Gl1.filter fun x => x != e5
  Tl.all fun t0 => stepN R4 t0 fun base0 =>
  (base0 < r5 + 3 || r5 + 5 < base0) ||
  (Gl2.sublistsLen 2).all fun E34 =>
  let R6 := E34 ++ R4
  stepN R6 t0 fun rt0 =>
  (rt0 != r5 + 3) ||
  let R7 := t0 :: R6
  let Gl3 := Gl2.filter fun x => !E34.contains x
  Gl3.all fun e7 => stepN R7 e7 fun r7 =>
  let R8 := e7 :: R7
  Gl3.all fun e6 => stepN R8 e6 fun r6 =>
  let R9 := e6 :: R8
  let tc := absDiff (r6 + 4) (r7 + 5)
  Gl3.all fun e8 => stepN R9 e8 fun _ =>
  let R10 := e8 :: R9
  Tl.all fun t1 => stepN R10 t1 fun rt1 =>
  (rt1 + 2 != tc) ||
  let R11 := t1 :: R10
  E34.all fun e4 => stepN R4 e4 fun r4 =>
  E34.all fun e3 => stepN (e4 :: R4) e3 fun r3 =>
  let tb := absDiff (r3 + 4) (r4 + 5)
  Tl.all fun t2 => stepN R11 t2 fun rt2 =>
  (rt2 + 1 != tb) ||
  let R12 := t2 :: R11
  E12.all fun e2 => stepN [e0] e2 fun r2 =>
  E12.all fun e1 => stepN [e2, e0] e1 fun r1 =>
  let ta := absDiff (r1 + 2) (r2 + 3)
  Tl.all fun t3 => stepN R12 t3 fun rt3 =>
  (rt3 != ta) ||
  leaf [e0, e1, e2, e3, e4, e5, e6, e7, e8] [t0, t1, t2, t3]

def tagH256Search : TagH256Schedule → List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool
  | .w1a    => tagH256SearchW1a
  | .w2Opt9 => tagH256SearchW2

private theorem bool_or_elim {c k : Bool} (h : (c || k) = true) (hc : c = false) : k = true := by
  simpa [hc] using h

theorem tagH256SearchW1a_sound {Gl Tl : List ℕ} {leaf : List ℕ → List ℕ → Bool}
    (hS : tagH256SearchW1a Gl Tl leaf = true) {a : Fin 9 → ℕ} {b : Fin 4 → ℕ}
    (ha : ∀ i, a i ∈ Gl) (hb : ∀ k, b k ∈ Tl) (hc : TagH256ClosedW1a a b) :
    leaf [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8] [b 0, b 1, b 2, b 3] = true := by
  obtain ⟨n0, n4, n3, n2, nb0, n7, n6, n5, nb1, n8, nb2, nb3, c0, c1, c2, c3⟩ := hc
  have hE01n : [a 0, a 1].Nodup := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at n0
    simp [n0]
  obtain ⟨E01, hE01p, hE01s⟩ := List.subperm_of_subset hE01n (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ha _)
  have hE01 : E01 ∈ Gl.sublistsLen 2 :=
    List.mem_sublistsLen.mpr ⟨hE01s, by simp [hE01p.length_eq]⟩
  have hP3 : (a 4 :: E01).Perm [a 4, a 0, a 1] := hE01p.cons (a 4)
  have hmemGl1 : ∀ x, x ∈ Gl → x ∉ [a 0, a 1] → x ∈ Gl.filter (fun y => !E01.contains y) := by
    intro x hx hnot
    refine List.mem_filter.mpr ⟨hx, ?_⟩
    have : x ∉ E01 := fun hm => hnot (hE01p.mem_iff.mp hm)
    simpa [List.contains_iff_mem] using this
  have hmemGl2 : ∀ x, x ∈ Gl → x ∉ [a 4, a 0, a 1] →
      x ∈ (Gl.filter fun y => !E01.contains y).filter (fun y => y != a 4) := by
    intro x hx hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    refine List.mem_filter.mpr ⟨hmemGl1 x hx (by simp [hnot.2]), ?_⟩
    simp [hnot.1]
  have ha2_not3 : a 2 ∉ [a 4, a 0, a 1] := fun hm => n2 (List.mem_cons_of_mem _ hm)
  have hE23n : [a 2, a 3].Nodup := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n2
    simp [n2.1]
  obtain ⟨E23, hE23p, hE23s⟩ := List.subperm_of_subset hE23n (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hmemGl2 (a 2) (ha 2) ha2_not3
    · exact hmemGl2 (a 3) (ha 3) n3)
  have hE23 : E23 ∈ ((Gl.filter fun y => !E01.contains y).filter (fun y => y != a 4)).sublistsLen 2 :=
    List.mem_sublistsLen.mpr ⟨hE23s, by simp [hE23p.length_eq]⟩
  have hP5 : (E23 ++ a 4 :: E01).Perm [a 2, a 3, a 4, a 0, a 1] := hE23p.append hP3
  have hP6 := hP5.cons (b 0)
  have hP7 := hP6.cons (a 7)
  have hP8 := hP7.cons (a 6)
  have hP9 := hP8.cons (a 5)
  have hP10 := hP9.cons (b 1)
  have hP11 := hP10.cons (a 8)
  have hP12 := hP11.cons (b 2)
  have hmemGl3 : ∀ x, x ∈ Gl → x ∉ [a 2, a 3, a 4, a 0, a 1] →
      x ∈ ((Gl.filter fun y => !E01.contains y).filter (fun y => y != a 4)).filter
        (fun y => !E23.contains y) := by
    intro x hx hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    refine List.mem_filter.mpr ⟨hmemGl2 x hx (by simp [hnot.2.2]), ?_⟩
    have : x ∉ E23 := fun hm => by
      have hm' := hE23p.mem_iff.mp hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with rfl | rfl <;> [exact hnot.1 rfl; exact hnot.2.1 rfl]
    simpa [List.contains_iff_mem] using this
  have ha7_not5 : a 7 ∉ [a 2, a 3, a 4, a 0, a 1] := fun hm => n7 (List.mem_cons_of_mem _ hm)
  have ha6_not5 : a 6 ∉ [a 2, a 3, a 4, a 0, a 1] :=
    fun hm => n6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have ha5_not5 : a 5 ∉ [a 2, a 3, a 4, a 0, a 1] :=
    fun hm => n5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
  have ha8_not5 : a 8 ∉ [a 2, a 3, a 4, a 0, a 1] :=
    fun hm => n8 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))))
  have hb0_not3 : b 0 ∉ [a 4, a 0, a 1] :=
    fun hm => nb0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have s1 := List.all_eq_true.mp hS E01 hE01
  have s2 := stepN_elim (List.all_eq_true.mp s1 (a 4) (hmemGl1 (a 4) (ha 4) n4))
    (by rw [hE01p.mem_iff]; exact n4)
  have s3 := stepN_elim (List.all_eq_true.mp s2 (b 0) (hb 0)) (by rw [hP3.mem_iff]; exact hb0_not3)
  have hbase0 : (decide (nIdx (a 4 :: E01) (b 0) < nIdx E01 (a 4) + 3) ||
      decide (nIdx E01 (a 4) + 5 < nIdx (a 4 :: E01) (b 0))) = false := by
    rw [nIdx_perm hP3, nIdx_perm hE01p]
    have h1 := nIdx_cons_bounds (a 2) [a 3, a 4, a 0, a 1] (b 0)
    have h2 := nIdx_cons_bounds (a 3) [a 4, a 0, a 1] (b 0)
    have hlo : ¬ (nIdx [a 4, a 0, a 1] (b 0) < nIdx [a 0, a 1] (a 4) + 3) := by omega
    have hhi : ¬ (nIdx [a 0, a 1] (a 4) + 5 < nIdx [a 4, a 0, a 1] (b 0)) := by omega
    simp [hlo, hhi]
  have s4 := bool_or_elim s3 hbase0
  have s5 := List.all_eq_true.mp s4 E23 hE23
  have s6 := stepN_elim s5 (by rw [hP5.mem_iff]; exact nb0)
  have s7 := guard_elim s6 (by rw [nIdx_perm hP5, nIdx_perm hE01p]; exact c0)
  have s8 := stepN_elim (List.all_eq_true.mp s7 (a 7) (hmemGl3 (a 7) (ha 7) ha7_not5))
    (by rw [hP6.mem_iff]; exact n7)
  have s9 := stepN_elim (List.all_eq_true.mp s8 (a 6) (hmemGl3 (a 6) (ha 6) ha6_not5))
    (by rw [hP7.mem_iff]; exact n6)
  have s10 := stepN_elim (List.all_eq_true.mp s9 (a 5) (hmemGl3 (a 5) (ha 5) ha5_not5))
    (by rw [hP8.mem_iff]; exact n5)
  have s11 := stepN_elim (List.all_eq_true.mp s10 (b 1) (hb 1)) (by rw [hP9.mem_iff]; exact nb1)
  have s12 := guard_elim s11 (by
    rw [nIdx_perm hP9, nIdx_perm hP8, nIdx_perm hP7, nIdx_perm hP6]; exact c1)
  have s13 := stepN_elim (List.all_eq_true.mp s12 (a 8) (hmemGl3 (a 8) (ha 8) ha8_not5))
    (by rw [hP10.mem_iff]; exact n8)
  have s14 := stepN_elim (List.all_eq_true.mp s13 (a 3) (hE23p.mem_iff.mpr (by simp)))
    (by rw [hP3.mem_iff]; exact n3)
  have s15 := stepN_elim (List.all_eq_true.mp s14 (a 2) (hE23p.mem_iff.mpr (by simp)))
    (by rw [(hP3.cons (a 3)).mem_iff]; exact n2)
  have s16 := stepN_elim (List.all_eq_true.mp s15 (b 2) (hb 2)) (by rw [hP11.mem_iff]; exact nb2)
  have s17 := guard_elim s16 (by
    rw [nIdx_perm hP11, nIdx_perm (hP3.cons (a 3)), nIdx_perm hP3]; exact c2)
  have s18 := stepN_elim (List.all_eq_true.mp s17 (a 1) (hE01p.mem_iff.mpr (by simp)))
    List.not_mem_nil
  have s19 := stepN_elim (List.all_eq_true.mp s18 (a 0) (hE01p.mem_iff.mpr (by simp))) n0
  have s20 := stepN_elim (List.all_eq_true.mp s19 (b 3) (hb 3)) (by rw [hP12.mem_iff]; exact nb3)
  exact guard_elim s20 (by rw [nIdx_perm hP12, nIdx_nil]; exact c3)

theorem tagH256SearchW2_sound {Gl Tl : List ℕ} {leaf : List ℕ → List ℕ → Bool}
    (hS : tagH256SearchW2 Gl Tl leaf = true) {a : Fin 9 → ℕ} {b : Fin 4 → ℕ}
    (ha : ∀ i, a i ∈ Gl) (hb : ∀ k, b k ∈ Tl) (hc : TagH256ClosedW2 a b) :
    leaf [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8] [b 0, b 1, b 2, b 3] = true := by
  obtain ⟨n2, n1, n5, n4, n3, nb0, n7, n6, n8, nb1, nb2, nb3, c0, c1, c2, c3⟩ := hc
  have hmemGl0 : ∀ x, x ∈ Gl → x ≠ a 0 → x ∈ Gl.filter (fun y => y != a 0) := by
    intro x hx hne; exact List.mem_filter.mpr ⟨hx, by simp [hne]⟩
  have ha2_ne0 : a 2 ≠ a 0 := by simpa using n2
  have ha1_ne0 : a 1 ≠ a 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n1; exact n1.2
  have hE12n : [a 1, a 2].Nodup := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n1; simp [n1.1]
  obtain ⟨E12, hE12p, hE12s⟩ := List.subperm_of_subset hE12n (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hmemGl0 (a 1) (ha 1) ha1_ne0
    · exact hmemGl0 (a 2) (ha 2) ha2_ne0)
  have hE12 : E12 ∈ (Gl.filter fun y => y != a 0).sublistsLen 2 :=
    List.mem_sublistsLen.mpr ⟨hE12s, by simp [hE12p.length_eq]⟩
  have hP3 : (a 0 :: E12).Perm [a 1, a 2, a 0] :=
    (hE12p.cons (a 0)).trans (by
      have h1 : [a 0, a 1, a 2].Perm [a 1, a 0, a 2] := List.Perm.swap _ _ _
      have h2 : [a 1, a 0, a 2].Perm [a 1, a 2, a 0] := List.Perm.cons _ (List.Perm.swap _ _ _)
      exact h1.trans h2)
  have hP4 := hP3.cons (a 5)
  have hmemGl1 : ∀ x, x ∈ Gl → x ∉ [a 1, a 2, a 0] →
      x ∈ (Gl.filter fun y => y != a 0).filter (fun y => !E12.contains y) := by
    intro x hx hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    refine List.mem_filter.mpr ⟨hmemGl0 x hx hnot.2.2, ?_⟩
    have : x ∉ E12 := fun hm => by
      have hm' := hE12p.mem_iff.mp hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with rfl | rfl <;> [exact hnot.1 rfl; exact hnot.2.1 rfl]
    simpa [List.contains_iff_mem] using this
  have hmemGl2 : ∀ x, x ∈ Gl → x ∉ [a 5, a 1, a 2, a 0] →
      x ∈ ((Gl.filter fun y => y != a 0).filter (fun y => !E12.contains y)).filter
        (fun y => y != a 5) := by
    intro x hx hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    refine List.mem_filter.mpr ⟨hmemGl1 x hx (by simp [hnot.2]), ?_⟩
    simp [hnot.1]
  have ha3_not4 : a 3 ∉ [a 5, a 1, a 2, a 0] := fun hm => n3 (List.mem_cons_of_mem _ hm)
  have hE34n : [a 3, a 4].Nodup := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n3; simp [n3.1]
  obtain ⟨E34, hE34p, hE34s⟩ := List.subperm_of_subset hE34n (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hmemGl2 (a 3) (ha 3) ha3_not4
    · exact hmemGl2 (a 4) (ha 4) n4)
  have hE34 : E34 ∈ (((Gl.filter fun y => y != a 0).filter (fun y => !E12.contains y)).filter
      (fun y => y != a 5)).sublistsLen 2 :=
    List.mem_sublistsLen.mpr ⟨hE34s, by simp [hE34p.length_eq]⟩
  have hP6 : (E34 ++ a 5 :: a 0 :: E12).Perm [a 3, a 4, a 5, a 1, a 2, a 0] := hE34p.append hP4
  have hP7 := hP6.cons (b 0)
  have hP8 := hP7.cons (a 7)
  have hP9 := hP8.cons (a 6)
  have hP10 := hP9.cons (a 8)
  have hP11 := hP10.cons (b 1)
  have hP12 := hP11.cons (b 2)
  have hmemGl3 : ∀ x, x ∈ Gl → x ∉ [a 3, a 4, a 5, a 1, a 2, a 0] →
      x ∈ (((Gl.filter fun y => y != a 0).filter (fun y => !E12.contains y)).filter
        (fun y => y != a 5)).filter (fun y => !E34.contains y) := by
    intro x hx hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    refine List.mem_filter.mpr ⟨hmemGl2 x hx (by simp [hnot.2.2]), ?_⟩
    have : x ∉ E34 := fun hm => by
      have hm' := hE34p.mem_iff.mp hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with rfl | rfl <;> [exact hnot.1 rfl; exact hnot.2.1 rfl]
    simpa [List.contains_iff_mem] using this
  have ha7_not6 : a 7 ∉ [a 3, a 4, a 5, a 1, a 2, a 0] := fun hm => n7 (List.mem_cons_of_mem _ hm)
  have ha6_not6 : a 6 ∉ [a 3, a 4, a 5, a 1, a 2, a 0] :=
    fun hm => n6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have ha8_not6 : a 8 ∉ [a 3, a 4, a 5, a 1, a 2, a 0] :=
    fun hm => n8 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
  have hb0_not4 : b 0 ∉ [a 5, a 1, a 2, a 0] :=
    fun hm => nb0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have s0 := List.all_eq_true.mp hS (a 0) (ha 0)
  have s1 := List.all_eq_true.mp s0 E12 hE12
  have s2 := stepN_elim (List.all_eq_true.mp s1 (a 5) (hmemGl1 (a 5) (ha 5) n5))
    (by rw [hP3.mem_iff]; exact n5)
  have s3 := stepN_elim (List.all_eq_true.mp s2 (b 0) (hb 0)) (by rw [hP4.mem_iff]; exact hb0_not4)
  have hbase0 : (decide (nIdx (a 5 :: a 0 :: E12) (b 0) < nIdx (a 0 :: E12) (a 5) + 3) ||
      decide (nIdx (a 0 :: E12) (a 5) + 5 < nIdx (a 5 :: a 0 :: E12) (b 0))) = false := by
    rw [nIdx_perm hP4, nIdx_perm hP3]
    have h1 := nIdx_cons_bounds (a 3) [a 4, a 5, a 1, a 2, a 0] (b 0)
    have h2 := nIdx_cons_bounds (a 4) [a 5, a 1, a 2, a 0] (b 0)
    have hlo : ¬ (nIdx [a 5, a 1, a 2, a 0] (b 0) < nIdx [a 1, a 2, a 0] (a 5) + 3) := by omega
    have hhi : ¬ (nIdx [a 1, a 2, a 0] (a 5) + 5 < nIdx [a 5, a 1, a 2, a 0] (b 0)) := by omega
    simp [hlo, hhi]
  have s4 := bool_or_elim s3 hbase0
  have s5 := List.all_eq_true.mp s4 E34 hE34
  have s6 := stepN_elim s5 (by rw [hP6.mem_iff]; exact nb0)
  have s7 := guard_elim s6 (by rw [nIdx_perm hP6, nIdx_perm hP3]; exact c0)
  have s8 := stepN_elim (List.all_eq_true.mp s7 (a 7) (hmemGl3 (a 7) (ha 7) ha7_not6))
    (by rw [hP7.mem_iff]; exact n7)
  have s9 := stepN_elim (List.all_eq_true.mp s8 (a 6) (hmemGl3 (a 6) (ha 6) ha6_not6))
    (by rw [hP8.mem_iff]; exact n6)
  have s10 := stepN_elim (List.all_eq_true.mp s9 (a 8) (hmemGl3 (a 8) (ha 8) ha8_not6))
    (by rw [hP9.mem_iff]; exact n8)
  have s11 := stepN_elim (List.all_eq_true.mp s10 (b 1) (hb 1)) (by rw [hP10.mem_iff]; exact nb1)
  have s12 := guard_elim s11 (by rw [nIdx_perm hP10, nIdx_perm hP8, nIdx_perm hP7]; exact c1)
  have s13 := stepN_elim (List.all_eq_true.mp s12 (a 4) (hE34p.mem_iff.mpr (by simp)))
    (by rw [hP4.mem_iff]; exact n4)
  have s14 := stepN_elim (List.all_eq_true.mp s13 (a 3) (hE34p.mem_iff.mpr (by simp)))
    (by rw [(hP4.cons (a 4)).mem_iff]; exact n3)
  have s15 := stepN_elim (List.all_eq_true.mp s14 (b 2) (hb 2)) (by rw [hP11.mem_iff]; exact nb2)
  have s16 := guard_elim s15 (by
    rw [nIdx_perm hP11, nIdx_perm (hP4.cons (a 4)), nIdx_perm hP4]; exact c2)
  have s17 := stepN_elim (List.all_eq_true.mp s16 (a 2) (hE12p.mem_iff.mpr (by simp))) n2
  have s18 := stepN_elim (List.all_eq_true.mp s17 (a 1) (hE12p.mem_iff.mpr (by simp))) n1
  have s19 := stepN_elim (List.all_eq_true.mp s18 (b 3) (hb 3)) (by rw [hP12.mem_iff]; exact nb3)
  exact guard_elim s19 (by rw [nIdx_perm hP12]; exact c3)

theorem tagH256Search_sound {sched : TagH256Schedule} {Gl Tl : List ℕ}
    {leaf : List ℕ → List ℕ → Bool}
    (hS : tagH256Search sched Gl Tl leaf = true) {a : Fin 9 → ℕ} {b : Fin 4 → ℕ}
    (ha : ∀ i, a i ∈ Gl) (hb : ∀ k, b k ∈ Tl) (hc : TagH256Closed sched a b) :
    leaf [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8] [b 0, b 1, b 2, b 3] = true := by
  cases sched with
  | w1a => exact tagH256SearchW1a_sound hS ha hb hc
  | w2Opt9 => exact tagH256SearchW2_sound hS ha hb hc

/-- Values of a `tags-h256` arrangement pair `(f, g)` as lists of naturals. -/
def pairValsH256 {N : ℕ} (p : (Fin 9 → Fin N) × (Fin 4 → Fin N)) : List ℕ × List ℕ :=
  (List.ofFn fun i => (p.1 i).val, List.ofFn fun k => (p.2 k).val)

theorem pairValsH256_injective {N : ℕ} : Function.Injective (pairValsH256 (N := N)) := by
  rintro ⟨f, g⟩ ⟨f', g'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e1 := List.ofFn_injective h1
  have e2 := List.ofFn_injective h2
  exact Prod.ext (funext fun i => Fin.ext (congrFun e1 i)) (funext fun k => Fin.ext (congrFun e2 k))

/-- **Exact arrangement count from `tagH256Search`** for both `W1a` and `W2-Opt9`. -/
theorem tagH256ArrangementCount_eq_of_search {sched : TagH256Schedule} {N : ℕ}
    {G Tg : Finset (Fin N)} (Gl Tl : List ℕ)
    (L : List ((Fin 9 → Fin N) × (Fin 4 → Fin N)))
    (hG : ∀ x ∈ G, x.val ∈ Gl) (hT : ∀ x ∈ Tg, x.val ∈ Tl)
    (hS : tagH256Search sched Gl Tl (fun es ts => (L.map pairValsH256).contains (es, ts)) = true)
    (hL : ∀ p ∈ L, IsTagH256Arrangement sched N G Tg p.1 p.2)
    (hnd : (L.map pairValsH256).Nodup) :
    tagH256ArrangementCount sched N G Tg = L.length := by
  have hset : (univ.filter fun p : (Fin 9 → Fin N) × (Fin 4 → Fin N) =>
      IsTagH256Arrangement sched N G Tg p.1 p.2) = L.toFinset := by
    ext p
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨-, himg, -, hTg, hacc⟩
      obtain ⟨w, rest, hrun⟩ := tagH256Accepts_iff.mp hacc
      have hs := tagH256Search_sound hS
        (fun i => hG _ (himg ▸ mem_image_of_mem _ (mem_univ i))) (fun k => hT _ (hTg k))
        (tagH256Closed_of_run hrun)
      have hm : pairValsH256 p ∈ L.map pairValsH256 := by
        simpa [pairValsH256, List.ofFn_succ] using hs
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
      exact pairValsH256_injective hqp ▸ hq
    · exact hL p
  rw [tagH256ArrangementCount, hset, List.toFinset_card_of_nodup (List.Nodup.of_map _ hnd)]

end TagH256ClosedAndSearch


/-! ### Kernel-verified sample vectors for `W1a` and `W2-Opt9` (`N = 91`) -/

section CrossCheck

theorem not_tagH256Accepts_of_eval_none {sched : TagH256Schedule} {N : ℕ} {es : Fin 9 → Fin N}
    (h : tagH256Eval sched (List.finRange N) es = none) (ts : Fin 4 → Fin N) :
    ¬ TagH256Accepts sched N es ts := by
  intro hacc
  obtain ⟨w, rest, hrun⟩ := tagH256Accepts_iff.mp hacc
  have he := tagH256Eval_of_tagH256PoolRun hrun
  rw [h] at he
  cases he

theorem isTagH256Arrangement_of_vec {sched : TagH256Schedule} {N : ℕ} {v f : Fin 9 → Fin N}
    {tv g : Fin 4 → Fin N} (hv : Function.Injective v)
    (hf : ∀ i : Fin 9, ∃ j : Fin 9, v j = f i)
    (hg : ∀ k : Fin 4, ∃ j : Fin 4, tv j = g k)
    (hacc : TagH256Accepts sched N f g) :
    IsTagH256Arrangement sched N (univ.image v) (univ.image tv) f g := by
  refine ⟨injective_of_tagH256Accepts hacc, ?_, injective_tags_of_tagH256Accepts hacc, ?_, hacc⟩
  · refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj⟩ := hf i
      exact mem_image.mpr ⟨j, mem_univ j, hj⟩
    · rw [card_gates_of_tagH256Accepts hacc, card_image_of_injective _ hv, card_univ,
        Fintype.card_fin]
  · intro k
    obtain ⟨j, hj⟩ := hg k
    exact mem_image.mpr ⟨j, mem_univ j, hj⟩

/-- `W1a` sample vector (`μ = 1`): `tags = [52, 82, 40, 20]`,
`w = [44, 25, 50, 87, 51, 69, 32, 39, 7]`. -/
def w1aVec1 : Fin 9 → Fin 91 := ![43, 22, 49, 85, 47, 71, 27, 33, 5]
def w1aVec1Tags : Fin 4 → Fin 91 := ![52, 82, 40, 20]

theorem w1aVec1_run :
    (tagH256PoolRun .w1a (List.finRange 91) w1aVec1 w1aVec1Tags).map (fun r => List.ofFn r.1)
      = some [44, 25, 50, 87, 51, 69, 32, 39, 7] := by decide +kernel

theorem w1aVec1_accepts : TagH256Accepts .w1a 91 w1aVec1 w1aVec1Tags := by decide +kernel

theorem w1aVec1_count :
    tagH256ArrangementCount .w1a 91 (univ.image w1aVec1) (univ.image w1aVec1Tags) = 1 :=
  tagH256ArrangementCount_eq_of_search [43, 22, 49, 85, 47, 71, 27, 33, 5] [52, 82, 40, 20]
    [(w1aVec1, w1aVec1Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTagH256Arrangement_self w1aVec1_accepts) (by decide +kernel)

/-- `W1a` sample vector (`μ = 2`): `tags = [89, 77, 4, 25]`,
`w = [51, 74, 48, 53, 87, 86, 72, 59, 24]`. -/
def w1aVec2 : Fin 9 → Fin 91 := ![49, 71, 44, 48, 83, 88, 70, 55, 22]
def w1aVec2Tags : Fin 4 → Fin 91 := ![89, 77, 4, 25]

theorem w1aVec2_run :
    (tagH256PoolRun .w1a (List.finRange 91) w1aVec2 w1aVec2Tags).map (fun r => List.ofFn r.1)
      = some [51, 74, 48, 53, 87, 86, 72, 59, 24] := by decide +kernel

theorem w1aVec2_accepts : TagH256Accepts .w1a 91 w1aVec2 w1aVec2Tags := by decide +kernel

theorem w1aVec2_count :
    tagH256ArrangementCount .w1a 91 (univ.image w1aVec2) (univ.image w1aVec2Tags) = 2 := by
  have hv := injective_of_tagH256Accepts w1aVec2_accepts
  have p1 : IsTagH256Arrangement .w1a 91 (univ.image w1aVec2) (univ.image w1aVec2Tags)
      ![49, 71, 44, 48, 83, 88, 70, 55, 22] ![89, 77, 4, 25] :=
    isTagH256Arrangement_self w1aVec2_accepts
  have p2 : IsTagH256Arrangement .w1a 91 (univ.image w1aVec2) (univ.image w1aVec2Tags)
      ![48, 70, 44, 49, 83, 88, 71, 55, 22] ![89, 77, 4, 25] :=
    isTagH256Arrangement_of_vec hv (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine tagH256ArrangementCount_eq_of_search [49, 71, 44, 48, 83, 88, 70, 55, 22] [89, 77, 4, 25]
    [(![49, 71, 44, 48, 83, 88, 70, 55, 22], ![89, 77, 4, 25]),
     (![48, 70, 44, 49, 83, 88, 71, 55, 22], ![89, 77, 4, 25])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

/-- `W1a` rejected opening vector (`tagH256Eval = none`). -/
def w1aVecReject : Fin 9 → Fin 91 := ![10, 75, 22, 87, 86, 20, 51, 58, 56]

theorem w1aVecReject_none : tagH256Eval .w1a (List.finRange 91) w1aVecReject = none := by
  decide +kernel

theorem w1aVecReject_no_tags (ts : Fin 4 → Fin 91) : ¬ TagH256Accepts .w1a 91 w1aVecReject ts :=
  not_tagH256Accepts_of_eval_none w1aVecReject_none ts

/-- `W2-Opt9` sample vector (`μ = 1`): `tags = [57, 0, 65, 58]`,
`w = [74, 71, 21, 75, 17, 57, 8, 6, 40]`. -/
def w2Vec1 : Fin 9 → Fin 91 := ![74, 70, 18, 76, 12, 52, 5, 1, 41]
def w2Vec1Tags : Fin 4 → Fin 91 := ![57, 0, 65, 58]

theorem w2Vec1_run :
    (tagH256PoolRun .w2Opt9 (List.finRange 91) w2Vec1 w2Vec1Tags).map (fun r => List.ofFn r.1)
      = some [74, 71, 21, 75, 17, 57, 8, 6, 40] := by decide +kernel

theorem w2Vec1_accepts : TagH256Accepts .w2Opt9 91 w2Vec1 w2Vec1Tags := by decide +kernel

theorem w2Vec1_count :
    tagH256ArrangementCount .w2Opt9 91 (univ.image w2Vec1) (univ.image w2Vec1Tags) = 1 :=
  tagH256ArrangementCount_eq_of_search [74, 70, 18, 76, 12, 52, 5, 1, 41] [57, 0, 65, 58]
    [(w2Vec1, w2Vec1Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTagH256Arrangement_self w2Vec1_accepts) (by decide +kernel)

/-- `W2-Opt9` sample vector (`μ = 2 ≤ 4`): `tags = [74, 14, 32, 51]`,
`w = [66, 9, 53, 55, 27, 71, 26, 12, 64]`. -/
def w2Vec2 : Fin 9 → Fin 91 := ![66, 7, 50, 54, 23, 68, 25, 8, 69]
def w2Vec2Tags : Fin 4 → Fin 91 := ![74, 14, 32, 51]

theorem w2Vec2_run :
    (tagH256PoolRun .w2Opt9 (List.finRange 91) w2Vec2 w2Vec2Tags).map (fun r => List.ofFn r.1)
      = some [66, 9, 53, 55, 27, 71, 26, 12, 64] := by decide +kernel

theorem w2Vec2_accepts : TagH256Accepts .w2Opt9 91 w2Vec2 w2Vec2Tags := by decide +kernel

theorem w2Vec2_count :
    tagH256ArrangementCount .w2Opt9 91 (univ.image w2Vec2) (univ.image w2Vec2Tags) = 2 := by
  have hv := injective_of_tagH256Accepts w2Vec2_accepts
  have p1 : IsTagH256Arrangement .w2Opt9 91 (univ.image w2Vec2) (univ.image w2Vec2Tags)
      ![66, 7, 50, 54, 23, 68, 25, 8, 69] ![74, 14, 32, 51] :=
    isTagH256Arrangement_self w2Vec2_accepts
  have p2 : IsTagH256Arrangement .w2Opt9 91 (univ.image w2Vec2) (univ.image w2Vec2Tags)
      ![66, 54, 8, 23, 50, 68, 25, 7, 69] ![74, 14, 32, 51] :=
    isTagH256Arrangement_of_vec hv (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine tagH256ArrangementCount_eq_of_search [66, 7, 50, 54, 23, 68, 25, 8, 69] [74, 14, 32, 51]
    [(![66, 7, 50, 54, 23, 68, 25, 8, 69], ![74, 14, 32, 51]),
     (![66, 54, 8, 23, 50, 68, 25, 7, 69], ![74, 14, 32, 51])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

/-- `W2-Opt9` rejected opening vector (`tagH256Eval = none`). -/
def w2VecReject : Fin 9 → Fin 91 := ![65, 54, 74, 26, 50, 87, 36, 67, 39]

theorem w2VecReject_none : tagH256Eval .w2Opt9 (List.finRange 91) w2VecReject = none := by
  decide +kernel

theorem w2VecReject_no_tags (ts : Fin 4 → Fin 91) : ¬ TagH256Accepts .w2Opt9 91 w2VecReject ts :=
  not_tagH256Accepts_of_eval_none w2VecReject_none ts

end CrossCheck


/-! ### Secp256k1 matched-key targets for `tags-79-h256-turbo`, `tags-87-h256`, and `tags-85-h256` -/

set_option maxRecDepth 100000 in
/-- **78.994-bit matched-key forgery target for `tags-79-h256-turbo`** (`μ ≤ 1`,
`tags79TurboDSorted = [58, 58, 59×7]`): `2^(-78.995) < α-bound < 2^(-78.994)`. -/
theorem tags79Turbo_target_79 :
    arrNum 1 tags79TurboDSorted ^ 1000 * 2 ^ 78994 < (secpQ ^ 10) ^ 1000
    ∧ (secpQ ^ 10) ^ 1000 < arrNum 1 tags79TurboDSorted ^ 1000 * 2 ^ 78995 := by decide +kernel

set_option maxRecDepth 100000 in
theorem tags79Turbo_terms_79 :
    (arrMain 1 tags79TurboDSorted ^ 1000 * 2 ^ 78999 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrMain 1 tags79TurboDSorted ^ 1000 * 2 ^ 79000)
    ∧ (arrExc tags79TurboDSorted ^ 1000 * 2 ^ 87026 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrExc tags79TurboDSorted ^ 1000 * 2 ^ 87027) := by decide +kernel

/-- Star-topology matched-key main term for `tags-87-h256` (`μ = 1`, `tags87H256DSorted =
[58, 58, 58, 59×6]`): `q · ∏_i (4 L_i) = q^10 · 2^(-87.000)`. -/
def tags87H256MatchedMain : ℕ :=
  secpQ * ∏ i : Fin 9, 4 * Lmax (tags87H256DSorted i - 28)

/-- Star-topology matched-key exceptional sum for `tags-87-h256` (`μ = 1`). -/
def tags87H256MatchedExc : ℕ :=
  ∑ k : Fin 9,
    (∏ m : Fin 9, if m < k then 4 * Lmax (tags87H256DSorted m - 28) else 1) *
    excNum (tags87H256DSorted k) * secpQ ^ (8 - k.val)

/-- Star-topology matched-key numerator for `tags-87-h256` (`μ = 1`): `≈ q^10 · 2^(-86.850685)`. -/
def tags87H256MatchedNum : ℕ := tags87H256MatchedMain + tags87H256MatchedExc

/-- Star-topology matched-key numerator for `tags-85-h256` (`μ ≤ 4`, `W2-Opt9`):
`4 * tags87H256MatchedNum ≈ q^10 · 2^(-84.850685)`. -/
def tags85H256MatchedNum : ℕ := 4 * tags87H256MatchedNum

set_option maxRecDepth 100000 in
/-- **86.850-bit star-topology matched-key forgery target for `tags-87-h256`** (`μ ≤ 1`). -/
theorem tags87H256_target_87 :
    tags87H256MatchedNum ^ 1000 * 2 ^ 86850 < (secpQ ^ 10) ^ 1000
    ∧ (secpQ ^ 10) ^ 1000 < tags87H256MatchedNum ^ 1000 * 2 ^ 86851 := by decide +kernel

set_option maxRecDepth 100000 in
theorem tags87H256_terms_87 :
    (tags87H256MatchedMain ^ 1000 * 2 ^ 86999 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < tags87H256MatchedMain ^ 1000 * 2 ^ 87000)
    ∧ (tags87H256MatchedExc ^ 1000 * 2 ^ 90197 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < tags87H256MatchedExc ^ 1000 * 2 ^ 90198) := by decide +kernel

/-- **84.850-bit star-topology matched-key forgery target for `tags-85-h256`** (`μ ≤ 4`, `W2-Opt9`):
exact `4×` scaling (`2.000` bits) of `tags87H256_target_87`. -/
theorem tags85H256_target_85 :
    tags85H256MatchedNum ^ 1000 * 2 ^ 84850 < (secpQ ^ 10) ^ 1000
    ∧ (secpQ ^ 10) ^ 1000 < tags85H256MatchedNum ^ 1000 * 2 ^ 84851 := by
  have h4 : (4 : ℕ) ^ 1000 = 2 ^ 2000 := by
    calc (4 : ℕ) ^ 1000 = (2 ^ 2) ^ 1000 := rfl
    _ = 2 ^ (2 * 1000) := (pow_mul 2 2 1000).symm
    _ = 2 ^ 2000 := congrArg (2 ^ ·) (by decide)
  have heq : ∀ e : ℕ, tags85H256MatchedNum ^ 1000 * 2 ^ e =
      tags87H256MatchedNum ^ 1000 * 2 ^ (e + 2000) := by
    intro e
    unfold tags85H256MatchedNum
    rw [mul_pow, h4, mul_comm (2 ^ 2000), mul_assoc, ← pow_add, add_comm 2000 e]
  have h1 : 84850 + 2000 = 86850 := by decide
  have h2 : 84851 + 2000 = 86851 := by decide
  rw [heq 84850, heq 84851, h1, h2]
  exact tags87H256_target_87


/-! ### Packing condition for `N = 91` and raw single-bank nonce counts -/

/-- Sufficient packing condition `4 N (L + 1) < q` for `N = 91` at `L = L_31` (`D = 59`),
with `0.492` to `0.493` bits of room. -/
theorem multiPins91_packing_condition :
    4 * 91 * (Lmax 31 + 1) < secpQ ∧ 4 * 91 * (Lmax 31 + 1) = 4 * 91 * 2 ^ 247
    ∧ (4 * 91 * (Lmax 31 + 1)) ^ 1000 * 2 ^ 492 < secpQ ^ 1000
    ∧ secpQ ^ 1000 < (4 * 91 * (Lmax 31 + 1)) ^ 1000 * 2 ^ 493 := by
  decide +kernel

/-- Exact count of ordered 9-tuples of distinct entries from the 91-commitment pool:
`(91)_9 = 284,413,750,007,587,200 ≈ 2^57.981`. -/
def multiPins91Tuples : ℕ := Nat.descFactorial 91 9

theorem multiPins91_tuples_value :
    multiPins91Tuples = 284413750007587200
    ∧ 2 ^ 57980 < multiPins91Tuples ^ 1000
    ∧ multiPins91Tuples ^ 1000 < 2 ^ 57981 := by decide +kernel

/-- `(91)_9 ∏_i a_i`, times `q^9`, before the schedule/arrangement filter. -/
def multiPins91RawThetaNum (D : Fin 9 → ℕ) : ℕ :=
  multiPins91Tuples * ∏ i, 4 * (Lmax (D i - 28) - Lmax (D i - 29))

set_option maxRecDepth 100000 in
/-- **Raw single-bank per-challenge probability bracket** for `tags-87-h256` and `tags-85-h256`
(`3×58, 6×59`, `N = 91`): `2^(-29.071) < p_raw < 2^(-29.070)`. -/
theorem multiPins91_raw_nonce_counts_87H256 :
    multiPins91RawThetaNum tags87H256D ^ 1000 * 2 ^ 29070 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < multiPins91RawThetaNum tags87H256D ^ 1000 * 2 ^ 29071 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Raw single-bank per-challenge probability bracket** for `tags-79-h256-turbo`
(`2×58, 7×59`, `N = 91`): `2^(-21.071) < p_raw < 2^(-21.070)`. -/
theorem multiPins91_raw_nonce_counts_79Turbo :
    multiPins91RawThetaNum tags79TurboD ^ 1000 * 2 ^ 21070 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < multiPins91RawThetaNum tags79TurboD ^ 1000 * 2 ^ 21071 := by
  decide +kernel


/-! ### Exact combinatorial valid-tuple counts for `W1a` (`55.1758%`) and `W2-Opt9` (`83.9484%`) -/

section ExactValidCounts

/-- Exact `O(a · b)` count of triples `(j7, j6, j5) : Fin a × Fin b × Fin c` satisfying
`0 ≤ (j5 + 5 : ℤ) - (j6 + 6) + (j7 + 7) - 2 < hi` (i.e. `j6 ≤ j5 + j7 + 4 < j6 + hi`). -/
def j4TripleCount (a b c hi : ℕ) : ℕ :=
  natSum a fun j7 =>
    natSum b fun j6 =>
      min c (j6 + (hi - 4) - j7) - (j6 - (j7 + 4))

theorem card_j4Triple_eq {a b c hi : ℕ} (hhi : 4 ≤ hi) :
    (univ.filter fun p : Fin a × Fin b × Fin c =>
      p.2.1.val ≤ p.2.2.val + p.1.val + 4 ∧ p.2.2.val + p.1.val + 4 < p.2.1.val + hi).card
      = j4TripleCount a b c hi := by
  have h1 : (univ.filter fun p : Fin a × Fin b × Fin c =>
      p.2.1.val ≤ p.2.2.val + p.1.val + 4 ∧ p.2.2.val + p.1.val + 4 < p.2.1.val + hi).card
      = ∑ j7 : Fin a, ∑ j6 : Fin b,
          (univ.filter fun j5 : Fin c =>
            j6.val ≤ j5.val + j7.val + 4 ∧ j5.val + j7.val + 4 < j6.val + hi).card := by
    have hsig : ∀ (S : Finset (Fin a × Fin b × Fin c)),
        S.card = ∑ j7 : Fin a, ∑ j6 : Fin b,
          (univ.filter fun j5 : Fin c => (j7, j6, j5) ∈ S).card := by
      intro S
      rw [← Finset.sum_product', Finset.univ_product_univ]
      have := Finset.card_sigma (s := (univ : Finset (Fin a × Fin b)))
        (t := fun xy => univ.filter fun j5 : Fin c => (xy.1, xy.2, j5) ∈ S)
      rw [← this]
      refine Finset.card_bij (fun p _ => ⟨(p.1, p.2.1), p.2.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [mem_sigma, mem_univ, mem_filter, true_and, hp]
      · intro p1 _ p2 _ h
        rcases p1 with ⟨a1, b1, c1⟩; rcases p2 with ⟨a2, b2, c2⟩
        simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
      · intro ⟨⟨j7, j6⟩, j5⟩ h
        simp only [mem_sigma, mem_univ, mem_filter, true_and] at h
        exact ⟨(j7, j6, j5), h, rfl⟩
    rw [hsig]
    refine sum_congr rfl fun j7 _ => sum_congr rfl fun j6 _ => ?_
    congr 1; ext j5; simp
  rw [h1, j4TripleCount, ← sum_range_eq_natSum]
  rw [Fin.sum_univ_eq_sum_range (fun j7 : ℕ => ∑ j6 : Fin b,
    (univ.filter fun j5 : Fin c => j6.val ≤ j5.val + j7 + 4 ∧ j5.val + j7 + 4 < j6.val + hi).card)]
  refine sum_congr rfl fun j7 _ => ?_
  rw [← sum_range_eq_natSum,
    Fin.sum_univ_eq_sum_range (fun j6 : ℕ =>
      (univ.filter fun j5 : Fin c => j6 ≤ j5.val + j7 + 4 ∧ j5.val + j7 + 4 < j6 + hi).card)]
  refine sum_congr rfl fun j6 _ => ?_
  have hbij : (univ.filter fun j5 : Fin c =>
      j6 ≤ j5.val + j7 + 4 ∧ j5.val + j7 + 4 < j6 + hi).card
      = (Ico (j6 - (j7 + 4)) (min c (j6 + (hi - 4) - j7))).card := by
    refine Finset.card_bij (fun j5 _ => j5.val) ?_ ?_ ?_
    · intro j5 hj5
      have ⟨hlo, hhi'⟩ := (mem_filter.mp hj5).2
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro x _ y _ h; exact Fin.ext h
    · intro x hx
      obtain ⟨hlo, hhi'⟩ := mem_Ico.mp hx
      refine ⟨⟨x, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- Exact combinatorial valid-tuple count for `N = 91, H = 9, g = 4`:
- `w1a`: `8,044 × 83 × 7,519 × 385,926 × 81 = 156,927,586,749,332,328` (`55.1758%` of `(91)_9`)
- `w2Opt9`: `91 × 7,887 × 82 × 7,359 × 6,723 × 82 = 238,760,704,731,705,156` (`83.9484%` of `(91)_9`). -/
def multiPins91ValidTuples : TagH256Schedule → ℕ
  | .w1a =>
    absDiffPairCountZero 91 90 2 3 79 *
    83 *
    absDiffPairCountPos 88 87 4 5 1 81 *
    j4TripleCount 85 84 83 82 *
    81
  | .w2Opt9 =>
    91 *
    absDiffPairCountZero 90 89 2 3 79 *
    82 *
    absDiffPairCountPos 87 86 4 5 1 81 *
    absDiffPairCountPos 84 83 4 5 2 83 *
    82

theorem multiPins91ValidTuples_value :
    (absDiffPairCountZero 91 90 2 3 79 = 8044
      ∧ absDiffPairCountPos 88 87 4 5 1 81 = 7519
      ∧ j4TripleCount 85 84 83 82 = 385926
      ∧ multiPins91ValidTuples .w1a = 156927586749332328
      ∧ multiPins91ValidTuples .w1a ≤ multiPins91Tuples)
    ∧ (absDiffPairCountZero 90 89 2 3 79 = 7887
      ∧ absDiffPairCountPos 87 86 4 5 1 81 = 7359
      ∧ absDiffPairCountPos 84 83 4 5 2 83 = 6723
      ∧ multiPins91ValidTuples .w2Opt9 = 238760704731705156
      ∧ multiPins91ValidTuples .w2Opt9 ≤ multiPins91Tuples) := by
  decide +kernel

/-- The set of opening 9-tuples `es : Fin 9 → Fin 91` accepted by `TagH256Accepts sched 91` for
some 4-tag vector `ts`. -/
noncomputable def tagH256ValidSet (sched : TagH256Schedule) : Finset (Fin 9 → Fin 91) :=
  (Set.toFinite {es : Fin 9 → Fin 91 | ∃ ts : Fin 4 → Fin 91, TagH256Accepts sched 91 es ts}).toFinset

theorem mem_tagH256ValidSet {sched : TagH256Schedule} {es : Fin 9 → Fin 91} :
    es ∈ tagH256ValidSet sched ↔ ∃ ts : Fin 4 → Fin 91, TagH256Accepts sched 91 es ts := by
  simp [tagH256ValidSet]

set_option linter.constructorNameAsVariable false in
open scoped Classical in
/-- **Exact combinatorial bound on `tagH256ValidSet`** for BOTH `W1a` (`55.1758%`) and `W2-Opt9`
(`83.9484%`). -/
theorem card_tagH256ValidSet_le (sched : TagH256Schedule) :
    (tagH256ValidSet sched).card ≤ multiPins91ValidTuples sched := by
  cases sched with
  | w1a =>
    let S01 : Finset (Fin 91 × Fin 90) :=
      univ.filter fun p => absDiff (p.2.val + 2) (p.1.val + 3) < 79
    let S4 : Finset (Fin 83) := univ
    let S23 : Finset (Fin 88 × Fin 87) :=
      univ.filter fun p => 1 ≤ absDiff (p.2.val + 4) (p.1.val + 5) ∧
        absDiff (p.2.val + 4) (p.1.val + 5) < 81
    let S567 : Finset (Fin 85 × Fin 84 × Fin 83) :=
      univ.filter fun p =>
        p.2.1.val ≤ p.2.2.val + p.1.val + 4 ∧ p.2.2.val + p.1.val + 4 < p.2.1.val + 82
    let S8 : Finset (Fin 81) := univ
    have hS01 : S01.card = absDiffPairCountZero 91 90 2 3 79 :=
      card_absDiff_pairs_zero (by omega) (by omega)
    have hS4 : S4.card = 83 := by simp [S4]
    have hS23 : S23.card = absDiffPairCountPos 88 87 4 5 1 81 :=
      card_absDiff_pairs_pos (by omega) (by omega) (by omega)
    have hS567 : S567.card = j4TripleCount 85 84 83 82 := card_j4Triple_eq (by omega)
    have hS8 : S8.card = 81 := by simp [S8]
    have hP0 : (S01 ×ˢ S4 ×ˢ S23 ×ˢ S567 ×ˢ S8).card = multiPins91ValidTuples .w1a := by
      simp only [card_product, hS01, hS4, hS23, hS567, hS8, multiPins91ValidTuples, mul_assoc]
    obtain ⟨P, hP_card, hP_mem⟩ :
        ∃ P : Finset ((Fin 91 × Fin 90) × Fin 83 × (Fin 88 × Fin 87) × (Fin 85 × Fin 84 × Fin 83) × Fin 81),
          P.card = multiPins91ValidTuples .w1a ∧
          ∀ t, t ∈ P ↔
            absDiff (t.1.2.val + 2) (t.1.1.val + 3) < 79 ∧
            (1 ≤ absDiff (t.2.2.1.2.val + 4) (t.2.2.1.1.val + 5) ∧
              absDiff (t.2.2.1.2.val + 4) (t.2.2.1.1.val + 5) < 81) ∧
            (t.2.2.2.1.2.1.val ≤ t.2.2.2.1.2.2.val + t.2.2.2.1.1.val + 4 ∧
              t.2.2.2.1.2.2.val + t.2.2.2.1.1.val + 4 < t.2.2.2.1.2.1.val + 82) :=
      ⟨S01 ×ˢ S4 ×ˢ S23 ×ˢ S567 ×ˢ S8, hP0, fun t => by
        simp only [S01, S4, S23, S567, S8, mem_product, mem_filter, mem_univ, true_and, and_true]⟩
    rw [← hP_card]
    have hwit : ∀ es ∈ tagH256ValidSet .w1a,
        ∃ t ∈ P,
          ∃ ts rest, tagH256PoolRunDepth .w1a (List.finRange 91)
            (tagH256Numbers .w1a ![t.1.2.val, t.1.1.val, t.2.2.1.2.val, t.2.2.1.1.val,
              t.2.1.val, t.2.2.2.1.2.2.val, t.2.2.2.1.2.1.val, t.2.2.2.1.1.val, t.2.2.2.2.val])
            = some (es, ts, rest) := by
      intro es hes
      obtain ⟨ts, hacc⟩ := mem_tagH256ValidSet.mp hes
      obtain ⟨w, rest, hrun⟩ := tagH256Accepts_iff.mp hacc
      have hdepth := tagH256PoolRunDepth_of_tagH256PoolRun hrun
      obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
        rt1, p10, j8, p11, rt2, p12, rt3,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, c0, c1, c2, c3⟩ :=
        tagH256PoolRun_w1a_eq_some_iff.mp hrun
      have l0 : (List.finRange 91).length = 91 := List.length_finRange
      have := takeEntry_lt h1; have := takeEntry_lt h2; have := takeEntry_lt h3
      have := takeEntry_lt h4; have := takeEntry_lt h5; have := takeEntry_lt h6
      have := takeEntry_lt h7; have := takeEntry_lt h8; have := takeEntry_lt h9
      have := takeEntry_lt h10; have := takeEntry_lt h11; have := takeEntry_lt h12
      have := takeEntry_lt h13
      simp only [tagH256Join0, tagH256Join1, tagH256Join2, tagH256Join3, tagH256Numbers,
        tagH256Above, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2 c3
      rw [natAbs_sub_eq_absDiff] at c2 c3
      refine ⟨((⟨j1, by omega⟩, ⟨j0, by omega⟩),
               ⟨j4, by omega⟩,
               (⟨j3, by omega⟩, ⟨j2, by omega⟩),
               (⟨j7, by omega⟩, ⟨j6, by omega⟩, ⟨j5, by omega⟩),
               ⟨j8, by omega⟩), ?_, ts, rest, hdepth⟩
      rw [hP_mem]; dsimp only
      exact ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    let f : (Fin 9 → Fin 91) →
        (Fin 91 × Fin 90) × Fin 83 × (Fin 88 × Fin 87) × (Fin 85 × Fin 84 × Fin 83) × Fin 81 :=
      fun es => if h : es ∈ tagH256ValidSet .w1a then (hwit es h).choose else
        ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩, (⟨0, by omega⟩, ⟨0, by omega⟩),
         (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro es hes
      have hes' : es ∈ tagH256ValidSet .w1a := mem_coe.mp hes
      dsimp only [f]; rw [dite_eq_left hes']
      exact mem_coe.mpr (hwit es hes').choose_spec.1
    · intro es1 h1 es2 h2 hfeq
      have h1' : es1 ∈ tagH256ValidSet .w1a := mem_coe.mp h1
      have h2' : es2 ∈ tagH256ValidSet .w1a := mem_coe.mp h2
      dsimp only [f] at hfeq; rw [dite_eq_left h1', dite_eq_left h2'] at hfeq
      obtain ⟨ts1, rest1, hd1⟩ := (hwit es1 h1').choose_spec.2
      obtain ⟨ts2, rest2, hd2⟩ := (hwit es2 h2').choose_spec.2
      rw [hfeq] at hd1; rw [hd1] at hd2
      exact (Prod.mk.inj (Option.some.inj hd2)).1
  | w2Opt9 =>
    let S0 : Finset (Fin 91) := univ
    let S12 : Finset (Fin 90 × Fin 89) :=
      univ.filter fun p => absDiff (p.2.val + 2) (p.1.val + 3) < 79
    let S5 : Finset (Fin 82) := univ
    let S34 : Finset (Fin 87 × Fin 86) :=
      univ.filter fun p => 1 ≤ absDiff (p.2.val + 4) (p.1.val + 5) ∧
        absDiff (p.2.val + 4) (p.1.val + 5) < 81
    let S67 : Finset (Fin 84 × Fin 83) :=
      univ.filter fun p => 2 ≤ absDiff (p.2.val + 4) (p.1.val + 5) ∧
        absDiff (p.2.val + 4) (p.1.val + 5) < 83
    let S8 : Finset (Fin 82) := univ
    have hS0 : S0.card = 91 := by simp [S0]
    have hS12 : S12.card = absDiffPairCountZero 90 89 2 3 79 :=
      card_absDiff_pairs_zero (by omega) (by omega)
    have hS5 : S5.card = 82 := by simp [S5]
    have hS34 : S34.card = absDiffPairCountPos 87 86 4 5 1 81 :=
      card_absDiff_pairs_pos (by omega) (by omega) (by omega)
    have hS67 : S67.card = absDiffPairCountPos 84 83 4 5 2 83 :=
      card_absDiff_pairs_pos (by omega) (by omega) (by omega)
    have hS8 : S8.card = 82 := by simp [S8]
    have hP0 : (S0 ×ˢ S12 ×ˢ S5 ×ˢ S34 ×ˢ S67 ×ˢ S8).card = multiPins91ValidTuples .w2Opt9 := by
      simp only [card_product, hS0, hS12, hS5, hS34, hS67, hS8, multiPins91ValidTuples, mul_assoc]
    obtain ⟨P, hP_card, hP_mem⟩ :
        ∃ P : Finset (Fin 91 × (Fin 90 × Fin 89) × Fin 82 × (Fin 87 × Fin 86) × (Fin 84 × Fin 83) × Fin 82),
          P.card = multiPins91ValidTuples .w2Opt9 ∧
          ∀ t, t ∈ P ↔
            absDiff (t.2.1.2.val + 2) (t.2.1.1.val + 3) < 79 ∧
            (1 ≤ absDiff (t.2.2.2.1.2.val + 4) (t.2.2.2.1.1.val + 5) ∧
              absDiff (t.2.2.2.1.2.val + 4) (t.2.2.2.1.1.val + 5) < 81) ∧
            (2 ≤ absDiff (t.2.2.2.2.1.2.val + 4) (t.2.2.2.2.1.1.val + 5) ∧
              absDiff (t.2.2.2.2.1.2.val + 4) (t.2.2.2.2.1.1.val + 5) < 83) :=
      ⟨S0 ×ˢ S12 ×ˢ S5 ×ˢ S34 ×ˢ S67 ×ˢ S8, hP0, fun t => by
        simp only [S0, S12, S5, S34, S67, S8, mem_product, mem_filter, mem_univ, true_and, and_true]⟩
    rw [← hP_card]
    have hwit : ∀ es ∈ tagH256ValidSet .w2Opt9,
        ∃ t ∈ P,
          ∃ ts rest, tagH256PoolRunDepth .w2Opt9 (List.finRange 91)
            (tagH256Numbers .w2Opt9 ![t.1.val, t.2.1.2.val, t.2.1.1.val, t.2.2.2.1.2.val,
              t.2.2.2.1.1.val, t.2.2.1.val, t.2.2.2.2.1.2.val, t.2.2.2.2.1.1.val, t.2.2.2.2.2.val])
            = some (es, ts, rest) := by
      intro es hes
      obtain ⟨ts, hacc⟩ := mem_tagH256ValidSet.mp hes
      obtain ⟨w, rest, hrun⟩ := tagH256Accepts_iff.mp hacc
      have hdepth := tagH256PoolRunDepth_of_tagH256PoolRun hrun
      obtain ⟨j0, p1, j2, p2, j1, p3, j5, p4, j4, p5, j3, p6, rt0, p7, j7, p8, j6, p9,
        j8, p10, rt1, p11, rt2, p12, rt3,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, c0, c1, c2, c3⟩ :=
        tagH256PoolRun_w2_eq_some_iff.mp hrun
      have l0 : (List.finRange 91).length = 91 := List.length_finRange
      have := takeEntry_lt h1; have := takeEntry_lt h2; have := takeEntry_lt h3
      have := takeEntry_lt h4; have := takeEntry_lt h5; have := takeEntry_lt h6
      have := takeEntry_lt h7; have := takeEntry_lt h8; have := takeEntry_lt h9
      have := takeEntry_lt h10; have := takeEntry_lt h11; have := takeEntry_lt h12
      have := takeEntry_lt h13
      simp only [tagH256Join0, tagH256Join1, tagH256Join2, tagH256Join3, tagH256Numbers,
        tagH256Above, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        at c0 c1 c2 c3
      rw [natAbs_sub_eq_absDiff] at c1 c2 c3
      refine ⟨(⟨j0, by omega⟩,
               (⟨j2, by omega⟩, ⟨j1, by omega⟩),
               ⟨j5, by omega⟩,
               (⟨j4, by omega⟩, ⟨j3, by omega⟩),
               (⟨j7, by omega⟩, ⟨j6, by omega⟩),
               ⟨j8, by omega⟩), ?_, ts, rest, hdepth⟩
      rw [hP_mem]; dsimp only
      exact ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    let f : (Fin 9 → Fin 91) →
        Fin 91 × (Fin 90 × Fin 89) × Fin 82 × (Fin 87 × Fin 86) × (Fin 84 × Fin 83) × Fin 82 :=
      fun es => if h : es ∈ tagH256ValidSet .w2Opt9 then (hwit es h).choose else
        (⟨0, by omega⟩, (⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩,
         (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro es hes
      have hes' : es ∈ tagH256ValidSet .w2Opt9 := mem_coe.mp hes
      dsimp only [f]; rw [dite_eq_left hes']
      exact mem_coe.mpr (hwit es hes').choose_spec.1
    · intro es1 h1 es2 h2 hfeq
      have h1' : es1 ∈ tagH256ValidSet .w2Opt9 := mem_coe.mp h1
      have h2' : es2 ∈ tagH256ValidSet .w2Opt9 := mem_coe.mp h2
      dsimp only [f] at hfeq; rw [dite_eq_left h1', dite_eq_left h2'] at hfeq
      obtain ⟨ts1, rest1, hd1⟩ := (hwit es1 h1').choose_spec.2
      obtain ⟨ts2, rest2, hd2⟩ := (hwit es2 h2').choose_spec.2
      rw [hfeq] at hd1; rw [hd1] at hd2
      exact (Prod.mk.inj (Option.some.inj hd2)).1

/-- Exact valid-tuple single-bank nonce numerator `multiPins91ValidTuples sched · ∏_i a_i`. -/
def multiPins91ValidThetaNum (sched : TagH256Schedule) (D : Fin 9 → ℕ) : ℕ :=
  multiPins91ValidTuples sched * ∏ i, 4 * (Lmax (D i - 28) - Lmax (D i - 29))

theorem multiPins91ValidThetaNum_le_raw (sched : TagH256Schedule) (D : Fin 9 → ℕ) :
    multiPins91ValidThetaNum sched D ≤ multiPins91RawThetaNum D := by
  unfold multiPins91ValidThetaNum multiPins91RawThetaNum
  cases sched with
  | w1a => exact Nat.mul_le_mul_right _ multiPins91ValidTuples_value.1.2.2.2.2
  | w2Opt9 => exact Nat.mul_le_mul_right _ multiPins91ValidTuples_value.2.2.2.2.2

set_option maxRecDepth 100000 in
/-- **Exact combinatorial valid-tuple per-challenge probability brackets** (`N = 91`):
- `tags-87-h256` (`W1a`, `55.1758%`): `2^(-29.928) < p_valid < 2^(-29.927)`
- `tags-79-h256-turbo` (`W1a`, `55.1758%`): `2^(-21.928) < p_valid < 2^(-21.927)`
- `tags-85-h256` (`W2-Opt9`, `83.9484%`): `2^(-29.323) < p_valid < 2^(-29.322)`. -/
theorem multiPins91_valid_nonce_counts :
    (multiPins91ValidThetaNum .w1a tags87H256D ^ 1000 * 2 ^ 29927 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < multiPins91ValidThetaNum .w1a tags87H256D ^ 1000 * 2 ^ 29928)
    ∧ (multiPins91ValidThetaNum .w1a tags79TurboD ^ 1000 * 2 ^ 21927 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < multiPins91ValidThetaNum .w1a tags79TurboD ^ 1000 * 2 ^ 21928)
    ∧ (multiPins91ValidThetaNum .w2Opt9 tags85H256D ^ 1000 * 2 ^ 29322 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < multiPins91ValidThetaNum .w2Opt9 tags85H256D ^ 1000 * 2 ^ 29323) := by
  decide +kernel

end ExactValidCounts

end PQSB
