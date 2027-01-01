/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Standard+ Lock (`tags-87`, `opt-87-1b-n84-d6d0`): single-bank 84-commitment P2WSH lock with
asymmetric deferred post-tag `g = 5` schedule `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]`,
matching `src/tags_87.rs`.

The schedule removes 14 commitments (`9` openings + `5` tags, leaving `70` in the pool) in this
order:
* Group 1 `P2(0, 1)`: position 1 (`w_1 = r_1 + 3`), position 0 (`w_0 = r_0 + 2`),
  deferred `ta = |w_0 - w_1|`;
* Group 2 `F3sf(2, 3, 4)`: position 4 (`w_4 = r_4 + 6`), position 3 (`w_3 = r_3 + 5`),
  position 2 (`w_2 = r_2 + 4`), immediate tag 0 at depth `|w_3 - w_4| - 2`, deferred `tb = w_2`;
* Group 3 `F21(5, 6, 7)`: position 7 (`w_7 = r_7 + 7`), position 6 (`w_6 = r_6 + 6`),
  position 5 (`w_5 = r_5 + 5`), immediate tag 1 at depth `w_7 - 4`, deferred `tc = |w_5 - w_6|`;
* Group 4 `F1(8)`: position 8 (`w_8 = r_8 + 3`);
* Deferred tags LIFO: tag 2 at depth `tc - 2`, tag 3 at depth `tb - 1`, tag 4 at depth `ta`.

Because every tag is removed strictly after the positions that determine its depth, the five tags
are uniquely determined by the nine openings.

This file formalizes:
1. The `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]` pool check (`tag87PoolRun`), deterministic
   evaluator (`tag87Eval`, mirroring `eval_schedule`), and depth-driven script rule
   (`tag87PoolRunDepth`, mirroring `entries_of`), together with their equivalence on duplicate-free
   pools, permutation/disjointness invariants, tag uniqueness, and the 1-byte `CScriptNum` bound
   `w_ℓ ≤ 87 < 128`.
2. Arrangements (`IsTag87Arrangement`, `tag87ArrangementCount`), equality of order count and pair
   count (`tag87OrderCount_eq`), invariance under exposing tags of opened entries
   (`isTag87Arrangement_iff_union`), closed form (`Tag87Closed`), and the kernel-verified
   arrangement search (`tag87Search`, `tag87ArrangementCount_eq_of_search`).
3. Cross-check vectors verified in the Lean kernel against `src/tags_87.rs`.
4. Forgery bounds, secp256k1 87-bit target (`tags87_target_87`, `tags87_terms_87`,
   `tags87_forgery_87`), packing condition for `N = 84` (`multiPins84_packing_condition`), and
   raw single-bank nonce counts for `TwoLevelParams.lean`.
-/
module

public import PQSB.MultiPins113

@[expose] public section

set_option exponentiation.threshold 600

-- Primality of the secp256k1 group order is a hypothesis of the model, as in `Params.lean`.
set_option linter.concreteInstances false

namespace PQSB

open Finset

/-! ### Constants and window profiles for `tags-87` -/

/-- Single-bank active commitment pool size (`N = 84`). -/
def multiPins84N : ℕ := 84

/-- Production window profile `d = [58, 59, 59, 59, 59, 59, 57, 59, 59]` of `tags-87`
(`opt-87-1b-n84-d6d0`). -/
def tags87D87 : Fin 9 → ℕ := ![58, 59, 59, 59, 59, 59, 57, 59, 59]

/-- Sorted window profile `[57, 58, 59, 59, 59, 59, 59, 59, 59]` of `tags-87` (tightest gates
first for the `arrNum` peeling bound on the symmetric star topology `(D_i, D_9)`). -/
def tags87D87Sorted : Fin 9 → ℕ := ![57, 58, 59, 59, 59, 59, 59, 59, 59]

/-- Production window profile `d = [58, 59, 59, 59, 59, 59, 58, 59, 59]` of `tags-79-h256-turbo`
(differing from `tags87D87` by one byte at gate 6: `58` vs `57`). -/
def tags79TurboD : Fin 9 → ℕ := ![58, 59, 59, 59, 59, 59, 58, 59, 59]

/-- Sorted window profile `[58, 58, 59, 59, 59, 59, 59, 59, 59]` of `tags-79-h256-turbo` (tightest
gates first for the `arrNum` peeling bound on the symmetric star topology `(D_i, D_9)`). -/
def tags79TurboDSorted : Fin 9 → ℕ := ![58, 58, 59, 59, 59, 59, 59, 59, 59]

/-- Production window profile `d = [58, 59, 59, 59, 59, 59, 58, 59, 58]` of `tags-87-h256`
(balanced `3×58` at gates 0, 6, 8: lifts unconditional all-18-key security by `+4.66 b` to
`86.8436 b` while preserving exact Dual-52 `D_6 = 244 B / D_9 = 180 B`). -/
def tags87H256D : Fin 9 → ℕ := ![58, 59, 59, 59, 59, 59, 58, 59, 58]

/-- Sorted window profile `[58, 58, 58, 59, 59, 59, 59, 59, 59]` of `tags-87-h256` (tightest
gates first for the matched-key peeling bound on the symmetric star topology `(D_i, D_9)`). -/
def tags87H256DSorted : Fin 9 → ℕ := ![58, 58, 58, 59, 59, 59, 59, 59, 59]


/-! ### The `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]` pool rule (`N = 84, H = 9, g = 5`) -/

section Tag87PoolRule

variable {α : Type*} [DecidableEq α]

/-- `u_ℓ`: stack items lying above the pool when gate `ℓ`'s variable `OP_ROLL` runs:
`u = (2, 3, 4, 5, 6, 5, 6, 7, 3)`. -/
def tag87Above : Fin 9 → ℕ := ![2, 3, 4, 5, 6, 5, 6, 7, 3]

/-- The pool depth `r_ℓ = w_ℓ - u_ℓ` reached by witness number `w_ℓ`. -/
def tag87Depth (w : Fin 9 → ℕ) (ℓ : Fin 9) : ℤ := (w ℓ : ℤ) - tag87Above ℓ

/-- Witness numbers `w_ℓ = r_ℓ + u_ℓ` from pool depths `r`. -/
def tag87Numbers (r : Fin 9 → ℕ) : Fin 9 → ℕ := fun ℓ => r ℓ + tag87Above ℓ

/-- Tag 0 pool depth: `|w_3 - w_4| - 2` (immediate after Group 2 `F3sf(2, 3, 4)`). -/
def tag87Join0 (w : Fin 9 → ℕ) : ℤ := (((w 3 : ℤ) - w 4).natAbs : ℤ) - 2

/-- Tag 1 pool depth: `w_7 - 4` (immediate after Group 3 `F21(5, 6, 7)`). -/
def tag87Join1 (w : Fin 9 → ℕ) : ℤ := (w 7 : ℤ) - 4

/-- Tag 2 pool depth: `|w_5 - w_6| - 2` (deferred after Group 4 `F1(8)`). -/
def tag87Join2 (w : Fin 9 → ℕ) : ℤ := (((w 5 : ℤ) - w 6).natAbs : ℤ) - 2

/-- Tag 3 pool depth: `w_2 - 1` (deferred after tag 2). -/
def tag87Join3 (w : Fin 9 → ℕ) : ℤ := (w 2 : ℤ) - 1

/-- Tag 4 pool depth: `|w_0 - w_1|` (deferred after tag 3). -/
def tag87Join4 (w : Fin 9 → ℕ) : ℤ := (((w 0 : ℤ) - w 1).natAbs : ℤ)

/-- **The `tags-87` pool rule as a check.** Removes `es 1, es 0, es 4, es 3, es 2, ts 0,
es 7, es 6, es 5, ts 1, es 8, ts 2, ts 3, ts 4` in that order, and accepts when every tag depth
matches its join. -/
def tag87PoolRun (pool : List α) (es : Fin 9 → α) (ts : Fin 5 → α) :
    Option ((Fin 9 → ℕ) × List α) :=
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
  (takeEntry rt3.2 (ts 4)).bind fun rt4 =>
  let w := tag87Numbers ![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1]
  if (rt0.1 : ℤ) = tag87Join0 w ∧ (rt1.1 : ℤ) = tag87Join1 w ∧
      (rt2.1 : ℤ) = tag87Join2 w ∧ (rt3.1 : ℤ) = tag87Join3 w ∧
      (rt4.1 : ℤ) = tag87Join4 w then
    some (w, rt4.2)
  else none

/-- **Deterministic post-tag evaluator** (mirroring `eval_schedule` of `tags_87.rs`). Given the
pool and the nine opened entries `es`, removes the openings and directly pulls the five tags at
their computed join depths. -/
def tag87Eval (pool : List α) (es : Fin 9 → α) :
    Option ((Fin 5 → α) × (Fin 9 → ℕ) × List α) :=
  (takeEntry pool (es 1)).bind fun r1 =>
  (takeEntry r1.2 (es 0)).bind fun r0 =>
  (takeEntry r0.2 (es 4)).bind fun r4 =>
  (takeEntry r4.2 (es 3)).bind fun r3 =>
  (takeEntry r3.2 (es 2)).bind fun r2 =>
  let w0 := r0.1 + 2; let w1 := r1.1 + 3
  let w2 := r2.1 + 4; let w3 := r3.1 + 5; let w4 := r4.1 + 6
  (takeAtIdx r2.2 ((((w3 : ℤ) - w4).natAbs : ℤ) - 2)).bind fun rt0 =>
  (takeEntry rt0.2 (es 7)).bind fun r7 =>
  (takeEntry r7.2 (es 6)).bind fun r6 =>
  (takeEntry r6.2 (es 5)).bind fun r5 =>
  let w5 := r5.1 + 5; let w6 := r6.1 + 6; let w7 := r7.1 + 7
  (takeAtIdx r5.2 ((w7 : ℤ) - 4)).bind fun rt1 =>
  (takeEntry rt1.2 (es 8)).bind fun r8 =>
  let w8 := r8.1 + 3
  (takeAtIdx r8.2 ((((w5 : ℤ) - w6).natAbs : ℤ) - 2)).bind fun rt2 =>
  (takeAtIdx rt2.2 ((w2 : ℤ) - 1)).bind fun rt3 =>
  (takeAtIdx rt3.2 ((((w0 : ℤ) - w1).natAbs : ℤ))).map fun rt4 =>
  (![rt0.1, rt1.1, rt2.1, rt3.1, rt4.1], ![w0, w1, w2, w3, w4, w5, w6, w7, w8], rt4.2)

/-- **The depth-driven pool rule of Bitcoin Script** (mirroring `entries_of` of `tags_87.rs`).
Given witness numbers `w`, runs the 14 `OP_ROLL`s in the script's order and returns the nine
entries, five tags, and surviving pool. -/
def tag87PoolRunDepth (pool : List α) (w : Fin 9 → ℕ) :
    Option ((Fin 9 → α) × (Fin 5 → α) × List α) :=
  (takeAtIdx pool (tag87Depth w 1)).bind fun r1 =>
  (takeAtIdx r1.2 (tag87Depth w 0)).bind fun r0 =>
  (takeAtIdx r0.2 (tag87Depth w 4)).bind fun r4 =>
  (takeAtIdx r4.2 (tag87Depth w 3)).bind fun r3 =>
  (takeAtIdx r3.2 (tag87Depth w 2)).bind fun r2 =>
  (takeAtIdx r2.2 (tag87Join0 w)).bind fun rt0 =>
  (takeAtIdx rt0.2 (tag87Depth w 7)).bind fun r7 =>
  (takeAtIdx r7.2 (tag87Depth w 6)).bind fun r6 =>
  (takeAtIdx r6.2 (tag87Depth w 5)).bind fun r5 =>
  (takeAtIdx r5.2 (tag87Join1 w)).bind fun rt1 =>
  (takeAtIdx rt1.2 (tag87Depth w 8)).bind fun r8 =>
  (takeAtIdx r8.2 (tag87Join2 w)).bind fun rt2 =>
  (takeAtIdx rt2.2 (tag87Join3 w)).bind fun rt3 =>
  (takeAtIdx rt3.2 (tag87Join4 w)).map fun rt4 =>
  (![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1],
   ![rt0.1, rt1.1, rt2.1, rt3.1, rt4.1], rt4.2)

/-- Unfolded form of an accepted `tag87PoolRun`. -/
theorem tag87PoolRun_eq_some_iff {pool : List α} {es : Fin 9 → α} {ts : Fin 5 → α}
    {w : Fin 9 → ℕ} {rest : List α} :
    tag87PoolRun pool es ts = some (w, rest) ↔
      ∃ j1 p1 j0 p2 j4 p3 j3 p4 j2 p5 rt0 p6 j7 p7 j6 p8 j5 p9 rt1 p10 j8 p11
        rt2 p12 rt3 p13 rt4,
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
        takeEntry p12 (ts 3) = some (rt3, p13) ∧
        takeEntry p13 (ts 4) = some (rt4, rest) ∧
        w = tag87Numbers ![j0, j1, j2, j3, j4, j5, j6, j7, j8] ∧
        (rt0 : ℤ) = tag87Join0 w ∧ (rt1 : ℤ) = tag87Join1 w ∧
        (rt2 : ℤ) = tag87Join2 w ∧ (rt3 : ℤ) = tag87Join3 w ∧
        (rt4 : ℤ) = tag87Join4 w := by
  constructor
  · intro h
    unfold tag87PoolRun at h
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
    obtain ⟨⟨rt3, p13⟩, h13, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt4, r⟩, h14, hc⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at hc
    split_ifs at hc with hck
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
    exact ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
      rt1, p10, j8, p11, rt2, p12, rt3, p13, rt4,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, rfl, hck⟩
  · rintro ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
      rt1, p10, j8, p11, rt2, p12, rt3, p13, rt4,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, rfl, hck⟩
    unfold tag87PoolRun
    rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
      h5, Option.bind_some, h6, Option.bind_some, h7, Option.bind_some, h8, Option.bind_some,
      h9, Option.bind_some, h10, Option.bind_some, h11, Option.bind_some, h12, Option.bind_some,
      h13, Option.bind_some, h14, Option.bind_some]
    simp only [hck, and_self, ↓reduceIte]

/-- **Permutation invariant.** The nine opened entries, five tag entries, and surviving pool form
a permutation of the initial pool, so no commitment is ever used twice. -/
theorem tag87PoolRun_perm {pool : List α} {es : Fin 9 → α} {ts : Fin 5 → α}
    {w : Fin 9 → ℕ} {rest : List α} (h : tag87PoolRun pool es ts = some (w, rest)) :
    (List.ofFn es ++ List.ofFn ts ++ rest).Perm pool := by
  obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
    rt1, p10, j8, p11, rt2, p12, rt3, p13, rt4,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ :=
    tag87PoolRun_eq_some_iff.mp h
  have hcomb : (es 1 :: es 0 :: es 4 :: es 3 :: es 2 :: ts 0 :: es 7 :: es 6 :: es 5 ::
      ts 1 :: es 8 :: ts 2 :: ts 3 :: ts 4 :: rest).Perm pool := by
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
    refine (List.Perm.cons _ ?_).trans (takeEntry_perm h13)
    exact takeEntry_perm h14
  have hof : List.ofFn es ++ List.ofFn ts ++ rest
      = [es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, es 8, ts 0, ts 1, ts 2, ts 3, ts 4] ++
        rest := by
    simp [List.ofFn_succ]
  rw [hof]
  have hreord : ([es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, es 8, ts 0, ts 1, ts 2, ts 3,
      ts 4]).Perm
      [es 1, es 0, es 4, es 3, es 2, ts 0, es 7, es 6, es 5, ts 1, es 8, ts 2, ts 3, ts 4] := by
    refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
    have h234 : [es 2, es 3, es 4].Perm [es 4, es 3, es 2] :=
      (List.reverse_perm [es 2, es 3, es 4]).symm
    have h5678t : [es 5, es 6, es 7, es 8, ts 0, ts 1].Perm [ts 0, es 7, es 6, es 5, ts 1, es 8] := by
      refine (List.perm_middle (l₁ := [es 5, es 6, es 7, es 8]) (l₂ := [ts 1])).trans ?_
      refine List.Perm.cons _ ?_
      have h567 : [es 5, es 6, es 7].Perm [es 7, es 6, es 5] :=
        (List.reverse_perm [es 5, es 6, es 7]).symm
      exact (h567.append (List.Perm.swap (ts 1) (es 8) []))
    have hmid : ([es 2, es 3, es 4] ++ [es 5, es 6, es 7, es 8, ts 0, ts 1] ++ [ts 2, ts 3, ts 4]).Perm
        ([es 4, es 3, es 2] ++ [ts 0, es 7, es 6, es 5, ts 1, es 8] ++ [ts 2, ts 3, ts 4]) :=
      (h234.append h5678t).append_right _
    simpa using hmid
  exact (hreord.append_right rest).trans hcomb

/-- An accepted run removes 14 commitments: `pool.length - 14` remain (`70` for `N = 84`). -/
theorem tag87PoolRun_length {pool : List α} {es : Fin 9 → α} {ts : Fin 5 → α}
    {w : Fin 9 → ℕ} {rest : List α} (h : tag87PoolRun pool es ts = some (w, rest)) :
    rest.length = pool.length - 14 := by
  have hlen := (tag87PoolRun_perm h).length_eq
  simp only [List.length_append, List.length_ofFn] at hlen
  omega

/-- **Depth-driven rule implies the check (forward).** On a duplicate-free pool, running the 14
script `OP_ROLL`s from witness numbers `w` produces entries and tags accepted by `tag87PoolRun`
with the same numbers `w` and surviving pool. -/
theorem tag87PoolRun_of_depth {pool : List α} (hnd : pool.Nodup) {w : Fin 9 → ℕ}
    {es : Fin 9 → α} {ts : Fin 5 → α} {rest : List α}
    (h : tag87PoolRunDepth pool w = some (es, ts, rest)) :
    tag87PoolRun pool es ts = some (w, rest) := by
  unfold tag87PoolRunDepth at h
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
  obtain ⟨⟨t3, p13⟩, ht3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨t4, r⟩, ht4, heq⟩ := Option.map_eq_some_iff.mp h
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
  obtain ⟨nt3, kt3, dt3⟩ := takeEntry_of_takeAtIdx dt2 ht3
  obtain ⟨nt4, kt4, -⟩ := takeEntry_of_takeAtIdx dt3 ht4
  have hnn : ∀ ℓ : Fin 9, 0 ≤ tag87Depth w ℓ := by
    intro ℓ; fin_cases ℓ <;> assumption
  have hw : tag87Numbers ![(tag87Depth w 0).toNat, (tag87Depth w 1).toNat, (tag87Depth w 2).toNat,
      (tag87Depth w 3).toNat, (tag87Depth w 4).toNat, (tag87Depth w 5).toNat,
      (tag87Depth w 6).toNat, (tag87Depth w 7).toNat, (tag87Depth w 8).toNat] = w := by
    funext ℓ
    have hℓ := hnn ℓ
    fin_cases ℓ <;> dsimp [tag87Numbers, tag87Depth, tag87Above] at hℓ ⊢ <;> omega
  refine tag87PoolRun_eq_some_iff.mpr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _,
    k1, k0, k4, k3, k2, kt0, k7, k6, k5, kt1, k8, kt2, kt3, kt4, hw.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg nt0]
  · rw [Int.toNat_of_nonneg nt1]
  · rw [Int.toNat_of_nonneg nt2]
  · rw [Int.toNat_of_nonneg nt3]
  · rw [Int.toNat_of_nonneg nt4]

/-- **The check implies the depth-driven rule (converse).** Any entries and tags accepted by
`tag87PoolRun` are recovered by `tag87PoolRunDepth` from the returned witness numbers `w`. -/
theorem tag87PoolRunDepth_of_tag87PoolRun {pool : List α} {es : Fin 9 → α} {ts : Fin 5 → α}
    {w : Fin 9 → ℕ} {rest : List α} (h : tag87PoolRun pool es ts = some (w, rest)) :
    tag87PoolRunDepth pool w = some (es, ts, rest) := by
  obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
    rt1, p10, j8, p11, rt2, p12, rt3, p13, rt4,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, rfl, c0, c1, c2, c3, c4⟩ :=
    tag87PoolRun_eq_some_iff.mp h
  have hd : ∀ ℓ : Fin 9, tag87Depth (tag87Numbers ![j0, j1, j2, j3, j4, j5, j6, j7, j8]) ℓ
      = ((![j0, j1, j2, j3, j4, j5, j6, j7, j8] ℓ : ℕ) : ℤ) := by
    intro ℓ; simp [tag87Depth, tag87Numbers]
  have hes : ![es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, es 8] = es := by
    funext i; fin_cases i <;> rfl
  have hts : ![ts 0, ts 1, ts 2, ts 3, ts 4] = ts := by
    funext i; fin_cases i <;> rfl
  unfold tag87PoolRunDepth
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
    takeAtIdx_of_takeEntry h13, Option.bind_some, ← c4,
    takeAtIdx_of_takeEntry h14, Option.map_some, hes, hts]

/-- **Equivalence with deterministic `tag87Eval` (forward).** -/
theorem tag87PoolRun_of_eval {pool : List α} (hnd : pool.Nodup) {es : Fin 9 → α}
    {ts : Fin 5 → α} {w : Fin 9 → ℕ} {rest : List α}
    (h : tag87Eval pool es = some (ts, w, rest)) :
    tag87PoolRun pool es ts = some (w, rest) := by
  unfold tag87Eval at h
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
  obtain ⟨⟨t3, p13⟩, ht3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨t4, r⟩, ht4, heq⟩ := Option.map_eq_some_iff.mp h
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
  obtain ⟨nt3, kt3, dt3⟩ := takeEntry_of_takeAtIdx dt2 ht3
  obtain ⟨nt4, kt4, -⟩ := takeEntry_of_takeAtIdx dt3 ht4
  have hw : tag87Numbers ![j0, j1, j2, j3, j4, j5, j6, j7, j8] =
      ![j0 + 2, j1 + 3, j2 + 4, j3 + 5, j4 + 6, j5 + 5, j6 + 6, j7 + 7, j8 + 3] := by
    funext ℓ; fin_cases ℓ <;> rfl
  refine tag87PoolRun_eq_some_iff.mpr ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, _, p6,
    j7, p7, j6, p8, j5, p9, _, p10, j8, p11, _, p12, _, p13, _,
    h1, h0, h4, h3, h2, kt0, h7, h6, h5, kt1, h8, kt2, kt3, kt4, hw.symm,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg nt0]; rfl
  · rw [Int.toNat_of_nonneg nt1]; rfl
  · rw [Int.toNat_of_nonneg nt2]; rfl
  · rw [Int.toNat_of_nonneg nt3]; rfl
  · rw [Int.toNat_of_nonneg nt4]; rfl

/-- **Equivalence with deterministic `tag87Eval` (converse).** -/
theorem tag87Eval_of_tag87PoolRun {pool : List α} {es : Fin 9 → α} {ts : Fin 5 → α}
    {w : Fin 9 → ℕ} {rest : List α} (h : tag87PoolRun pool es ts = some (w, rest)) :
    tag87Eval pool es = some (ts, w, rest) := by
  obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
    rt1, p10, j8, p11, rt2, p12, rt3, p13, rt4,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, rfl, c0, c1, c2, c3, c4⟩ :=
    tag87PoolRun_eq_some_iff.mp h
  have hts : ![ts 0, ts 1, ts 2, ts 3, ts 4] = ts := by
    funext i; fin_cases i <;> rfl
  have hw : ![j0 + 2, j1 + 3, j2 + 4, j3 + 5, j4 + 6, j5 + 5, j6 + 6, j7 + 7, j8 + 3] =
      tag87Numbers ![j0, j1, j2, j3, j4, j5, j6, j7, j8] := by
    funext ℓ; fin_cases ℓ <;> rfl
  simp only [tag87Join0, tag87Join1, tag87Join2, tag87Join3, tag87Join4, tag87Numbers, tag87Above,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2 c3 c4
  unfold tag87Eval
  rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
    h5, Option.bind_some]
  dsimp only
  rw [← c0, takeAtIdx_of_takeEntry h6, Option.bind_some,
    h7, Option.bind_some, h8, Option.bind_some, h9, Option.bind_some]
  dsimp only
  rw [← c1, takeAtIdx_of_takeEntry h10, Option.bind_some, h11, Option.bind_some]
  dsimp only
  rw [← c2, takeAtIdx_of_takeEntry h12, Option.bind_some,
    ← c3, takeAtIdx_of_takeEntry h13, Option.bind_some,
    ← c4, takeAtIdx_of_takeEntry h14, Option.map_some, hts, hw]

/-- **Post-tag determinism.** For fixed openings `es`, the five tags `ts`, witness numbers `w`,
and surviving pool `rest` are uniquely determined. -/
theorem tag87PoolRun_tags_unique {pool : List α} {es : Fin 9 → α} {ts ts' : Fin 5 → α}
    {w w' : Fin 9 → ℕ} {rest rest' : List α}
    (h1 : tag87PoolRun pool es ts = some (w, rest))
    (h2 : tag87PoolRun pool es ts' = some (w', rest')) :
    ts = ts' ∧ w = w' ∧ rest = rest' := by
  have e1 := tag87Eval_of_tag87PoolRun h1
  have e2 := tag87Eval_of_tag87PoolRun h2
  rw [e1] at e2
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
  exact ⟨rfl, rfl, rfl⟩

/-- **1-byte `CScriptNum` bound for `tags-87`.** On a pool of `n` commitments, every witness
number satisfies `w ℓ ≤ n + 3` (`w_4 ≤ n + 3`, `w_1 ≤ n + 2`, etc.). For `n = 84`, every witness
number is at most `87 < 128`, so it always fits in a single-byte Bitcoin Script number. -/
theorem tag87PoolRun_numbers_le {pool : List α} {es : Fin 9 → α} {ts : Fin 5 → α}
    {w : Fin 9 → ℕ} {rest : List α} (h : tag87PoolRun pool es ts = some (w, rest)) (ℓ : Fin 9) :
    w ℓ ≤ pool.length + 3 := by
  obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
    rt1, p10, j8, p11, rt2, p12, rt3, p13, rt4,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, rfl, -⟩ :=
    tag87PoolRun_eq_some_iff.mp h
  have := takeEntry_lt h1; have := takeEntry_lt h2; have := takeEntry_lt h3
  have := takeEntry_lt h4; have := takeEntry_lt h5; have := takeEntry_lt h6
  have := takeEntry_lt h7; have := takeEntry_lt h8; have := takeEntry_lt h9
  have := takeEntry_lt h10; have := takeEntry_lt h11
  fin_cases ℓ <;> simp [tag87Numbers, tag87Above] <;> omega

end Tag87PoolRule


/-! ### Disclosure properties and arrangements -/

section Tag87Disclosure

variable {N : ℕ} {es : Fin 9 → Fin N} {ts : Fin 5 → Fin N}

/-- The `tags-87` check accepts openings `es` and tags `ts` on the full pool `0, …, N - 1`. -/
def Tag87Accepts (N : ℕ) (es : Fin 9 → Fin N) (ts : Fin 5 → Fin N) : Prop :=
  (tag87PoolRun (List.finRange N) es ts).isSome

instance (N : ℕ) (es : Fin 9 → Fin N) (ts : Fin 5 → Fin N) : Decidable (Tag87Accepts N es ts) := by
  unfold Tag87Accepts; infer_instance

theorem tag87Accepts_iff :
    Tag87Accepts N es ts ↔ ∃ w rest, tag87PoolRun (List.finRange N) es ts = some (w, rest) := by
  unfold Tag87Accepts
  constructor
  · intro h
    obtain ⟨⟨w, rest⟩, hw⟩ := Option.isSome_iff_exists.mp h
    exact ⟨w, rest, hw⟩
  · rintro ⟨w, rest, h⟩
    rw [h]; rfl

theorem tag87Accepts_tags_unique {ts' : Fin 5 → Fin N}
    (h1 : Tag87Accepts N es ts) (h2 : Tag87Accepts N es ts') : ts = ts' := by
  obtain ⟨w, rest, hr1⟩ := tag87Accepts_iff.mp h1
  obtain ⟨w', rest', hr2⟩ := tag87Accepts_iff.mp h2
  exact (tag87PoolRun_tags_unique hr1 hr2).1

theorem nodup_of_tag87Accepts (h : Tag87Accepts N es ts) :
    (List.ofFn es ++ List.ofFn ts).Nodup := by
  obtain ⟨w, rest, hrun⟩ := tag87Accepts_iff.mp h
  have hnd := (tag87PoolRun_perm hrun).nodup_iff.mpr (List.nodup_finRange N)
  exact (List.nodup_append.mp hnd).1

/-- Every accepted run opens 9 pairwise distinct entries. -/
theorem injective_of_tag87Accepts (h : Tag87Accepts N es ts) : Function.Injective es :=
  List.nodup_ofFn.mp (List.nodup_append.mp (nodup_of_tag87Accepts h)).1

/-- Every accepted run consumes 5 pairwise distinct tag entries. -/
theorem injective_tags_of_tag87Accepts (h : Tag87Accepts N es ts) : Function.Injective ts :=
  List.nodup_ofFn.mp (List.nodup_append.mp (nodup_of_tag87Accepts h)).2.1

/-- No tag entry coincides with any opened gate entry. -/
theorem disjoint_of_tag87Accepts (h : Tag87Accepts N es ts) :
    Disjoint (univ.image es) (univ.image ts) := by
  have hnd := List.nodup_append.mp (nodup_of_tag87Accepts h)
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  obtain ⟨k, -, hk⟩ := mem_image.mp hb
  exact hnd.2.2 (es i) (List.mem_ofFn.mpr ⟨i, rfl⟩) (es i) (List.mem_ofFn.mpr ⟨k, hk⟩) rfl

/-- The 9 opened entries have cardinality 9. -/
theorem card_gates_of_tag87Accepts (h : Tag87Accepts N es ts) : (univ.image es).card = 9 := by
  rw [card_image_of_injective _ (injective_of_tag87Accepts h), card_univ, Fintype.card_fin]

/-- The 5 tag entries have cardinality 5. -/
theorem card_tags_of_tag87Accepts (h : Tag87Accepts N es ts) : (univ.image ts).card = 5 := by
  rw [card_image_of_injective _ (injective_tags_of_tag87Accepts h), card_univ, Fintype.card_fin]

/-- A valid run removes 14 distinct commitments from the pool (`9` openings + `5` tags). -/
theorem card_used_of_tag87Accepts (h : Tag87Accepts N es ts) :
    (univ.image es ∪ univ.image ts).card = 14 := by
  rw [card_union_of_disjoint (disjoint_of_tag87Accepts h), card_gates_of_tag87Accepts h,
    card_tags_of_tag87Accepts h]

/-- A valid run leaves `N - 14` commitments in the pool (`70` for `N = 84`). -/
theorem rest_length_of_tag87Accepts {w : Fin 9 → ℕ} {rest : List (Fin N)}
    (h : tag87PoolRun (List.finRange N) es ts = some (w, rest)) : rest.length = N - 14 := by
  rw [tag87PoolRun_length h, List.length_finRange]

/-- On the 84-commitment pool every witness number is at most `87 < 128` (1-byte `CScriptNum`). -/
theorem tag87_84_numbers_le {es : Fin 9 → Fin 84} {ts : Fin 5 → Fin 84} {w : Fin 9 → ℕ}
    {rest : List (Fin 84)} (h : tag87PoolRun (List.finRange 84) es ts = some (w, rest))
    (ℓ : Fin 9) : w ℓ ≤ 87 ∧ w ℓ < 128 := by
  have := tag87PoolRun_numbers_le h ℓ
  rw [List.length_finRange] at this
  exact ⟨this, by omega⟩

/-- **An arrangement of a disclosure `(G, Tg)`**: an injective order `f` of the nine disclosed
openings and an injective aim `g` of the five disclosed tags that the `tags-87` check accepts.
When `Tg.card = 5`, this matches `arrangements_cap2` of `tags_87.rs` (uncapped). -/
def IsTag87Arrangement (N : ℕ) (G Tg : Finset (Fin N)) (f : Fin 9 → Fin N) (g : Fin 5 → Fin N) :
    Prop :=
  Function.Injective f ∧ univ.image f = G ∧ Function.Injective g ∧ (∀ k, g k ∈ Tg) ∧
    Tag87Accepts N f g

instance (N : ℕ) (G Tg : Finset (Fin N)) (f : Fin 9 → Fin N) (g : Fin 5 → Fin N) :
    Decidable (IsTag87Arrangement N G Tg f g) := by
  unfold IsTag87Arrangement; infer_instance

/-- The number of accepted arrangements `(f, g)` of a disclosure `(G, Tg)`. -/
def tag87ArrangementCount (N : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun p : (Fin 9 → Fin N) × (Fin 5 → Fin N) =>
    IsTag87Arrangement N G Tg p.1 p.2).card

/-- The number of orders `f` of the openings for which some aim `g` of the tags is accepted. -/
def tag87OrderCount (N : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun f : Fin 9 → Fin N => ∃ g, IsTag87Arrangement N G Tg f g).card

/-- **Exact equality between orders and pairs.** Because `tags-87` uses post-tags only, each
accepting order `f` determines its tag vector `g` uniquely, so
`tag87OrderCount = tag87ArrangementCount`. -/
theorem tag87OrderCount_eq (G Tg : Finset (Fin N)) :
    tag87OrderCount N G Tg = tag87ArrangementCount N G Tg := by
  unfold tag87OrderCount tag87ArrangementCount
  have himg : (univ.filter fun f : Fin 9 → Fin N => ∃ g, IsTag87Arrangement N G Tg f g)
      = (univ.filter fun p : (Fin 9 → Fin N) × (Fin 5 → Fin N) =>
          IsTag87Arrangement N G Tg p.1 p.2).image Prod.fst := by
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
    exact Prod.ext rfl (tag87Accepts_tags_unique ha1 ha2))

/-- The released pair is an arrangement of its own disclosure. -/
theorem isTag87Arrangement_self (h : Tag87Accepts N es ts) :
    IsTag87Arrangement N (univ.image es) (univ.image ts) es ts :=
  ⟨injective_of_tag87Accepts h, rfl, injective_tags_of_tag87Accepts h,
    fun k => mem_image_of_mem ts (mem_univ k), h⟩

/-- Every valid signature leaves at least one arrangement. -/
theorem one_le_tag87ArrangementCount (h : Tag87Accepts N es ts) :
    1 ≤ tag87ArrangementCount N (univ.image es) (univ.image ts) :=
  card_pos.mpr ⟨(es, ts), mem_filter.mpr ⟨mem_univ _, isTag87Arrangement_self h⟩⟩

/-- **Hashing opened scalars forward creates no extra arrangements.** A forger can compute the
tag `SHA256` of every opened entry in `G`, but all nine openings are consumed by the nine gate
positions and tags are disjoint from openings, so allowing tags from `G ∪ Tg` admits the exact
same arrangements. -/
theorem isTag87Arrangement_iff_union {G Tg : Finset (Fin N)} (f : Fin 9 → Fin N)
    (g : Fin 5 → Fin N) :
    IsTag87Arrangement N G Tg f g ↔
      Function.Injective f ∧ univ.image f = G ∧ Function.Injective g ∧ (∀ k, g k ∈ G ∪ Tg) ∧
        Tag87Accepts N f g := by
  constructor
  · rintro ⟨hf, himg, hg, hT, hacc⟩
    exact ⟨hf, himg, hg, fun k => mem_union_right _ (hT k), hacc⟩
  · rintro ⟨hf, himg, hg, hT, hacc⟩
    refine ⟨hf, himg, hg, fun k => ?_, hacc⟩
    rcases mem_union.mp (hT k) with hG | hk
    · exact absurd (mem_image_of_mem g (mem_univ k))
        (disjoint_left.mp (disjoint_of_tag87Accepts hacc) (himg ▸ hG))
    · exact hk

end Tag87Disclosure


/-! ### Closed form and kernel-verified arrangement search -/

section Tag87ClosedAndSearch

/-- **An accepted `tags-87` run in closed form** on the values `a : Fin 9 → ℕ` of the openings
and `b : Fin 5 → ℕ` of the tags: each commitment is absent from the prefix already removed, and
the five post-tag joins hold with pool depths written via `nIdx`. -/
def Tag87Closed (a : Fin 9 → ℕ) (b : Fin 5 → ℕ) : Prop :=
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
  b 4 ∉ [b 3, b 2, a 8, b 1, a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  -- tag 0: `rt0 + 2 = |w_3 - w_4|`
  nIdx [a 2, a 3, a 4, a 0, a 1] (b 0) + 2
    = absDiff (nIdx [a 4, a 0, a 1] (a 3) + 5) (nIdx [a 0, a 1] (a 4) + 6) ∧
  -- tag 1: `rt1 = w_7 - 4 = r_7 + 3`
  nIdx [a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] (b 1)
    = nIdx [b 0, a 2, a 3, a 4, a 0, a 1] (a 7) + 3 ∧
  -- tag 2: `rt2 + 2 = |w_5 - w_6|`
  nIdx [a 8, b 1, a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] (b 2) + 2
    = absDiff (nIdx [a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] (a 5) + 5)
        (nIdx [a 7, b 0, a 2, a 3, a 4, a 0, a 1] (a 6) + 6) ∧
  -- tag 3: `rt3 = w_2 - 1 = r_2 + 3`
  nIdx [b 2, a 8, b 1, a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] (b 3)
    = nIdx [a 3, a 4, a 0, a 1] (a 2) + 3 ∧
  -- tag 4: `rt4 = |w_0 - w_1|`
  nIdx [b 3, b 2, a 8, b 1, a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] (b 4)
    = absDiff (nIdx [a 1] (a 0) + 2) (a 1 + 3)

/-- An accepted `tag87PoolRun` satisfies `Tag87Closed`. -/
theorem tag87Closed_of_run {N : ℕ} {f : Fin 9 → Fin N} {g : Fin 5 → Fin N} {w : Fin 9 → ℕ}
    {rest : List (Fin N)} (h : tag87PoolRun (List.finRange N) f g = some (w, rest)) :
    Tag87Closed (fun i => (f i).val) (fun k => (g k).val) := by
  obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
    rt1, p10, j8, p11, rt2, p12, rt3, p13, rt4,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, rfl, c0, c1, c2, c3, c4⟩ :=
    tag87PoolRun_eq_some_iff.mp h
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
  obtain ⟨n13, rfl, rfl, d13⟩ := takeEntry_poolMinus d12 h13
  obtain ⟨n14, rfl, rfl, -⟩ := takeEntry_poolMinus d13 h14
  simp only [tag87Join0, tag87Join1, tag87Join2, tag87Join3, tag87Join4, tag87Numbers, tag87Above,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, List.map_cons, List.map_nil]
    at c0 c1 c2 c3 c4
  rw [natAbs_sub_eq_absDiff] at c0 c2 c4
  unfold Tag87Closed
  beta_reduce
  refine ⟨val_not_mem n2, val_not_mem n3, val_not_mem n4, val_not_mem n5, val_not_mem n6,
    val_not_mem n7, val_not_mem n8, val_not_mem n9, val_not_mem n10, val_not_mem n11,
    val_not_mem n12, val_not_mem n13, val_not_mem n14, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · have e : nIdx [] (f 1).val = (f 1).val := by simp [nIdx]
    rw [e] at c4
    omega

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

/-- **Kernel-friendly search over all `tags-87` arrangements.** Uses permutation invariance of
`nIdx` to pick the unordered pair `E2 = {e_0, e_1}` (36 choices), `e_4` (7 choices), `e_3`
(6 choices), and pre-filter `t_0` (5 choices) using `nIdx_cons_eq` before branching on `e_2`;
after `t_0`, picks `e_7` (4 choices) and pre-filters `t_1` (4 remaining) using two applications
of `nIdx_cons_bounds` before branching on the unordered pair `E56 = {e_5, e_6}`. Returns `true`
when every accepted arrangement satisfies `leaf`. -/
def tag87Search (Gl Tl : List ℕ) (leaf : List ℕ → List ℕ → Bool) : Bool :=
  (Gl.sublistsLen 2).all fun E2 =>
  let Gl1 := Gl.filter fun x => !E2.contains x
  Gl1.all fun e4 => stepN E2 e4 fun r4 =>
  let R3 := e4 :: E2
  Gl1.all fun e3 => stepN R3 e3 fun r3 =>
  let d34 := absDiff (r3 + 5) (r4 + 6)
  (d34 < 2) ||
  let R4 := e3 :: R3
  Tl.all fun t0 => stepN R4 t0 fun base0 =>
  (base0 + 2 != d34 && base0 + 1 != d34) ||
  Gl1.all fun e2 => stepN R4 e2 fun r2 =>
  let R5 := e2 :: R4
  stepN R5 t0 fun rt0 =>
  (rt0 + 2 != d34) ||
  let R6 := t0 :: R5
  let Gl2 := Gl1.filter fun x => x != e4 && x != e3 && x != e2
  Gl2.all fun e7 => stepN R6 e7 fun r7 =>
  let R7 := e7 :: R6
  let Gl3 := Gl2.filter fun x => x != e7
  Tl.all fun t1 => stepN R7 t1 fun base1 =>
  (base1 < r7 + 3 || r7 + 5 < base1) ||
  (Gl3.sublistsLen 2).all fun E56 =>
  let R9 := E56 ++ R7
  stepN R9 t1 fun rt1 =>
  (rt1 != r7 + 3) ||
  let R10 := t1 :: R9
  Gl3.all fun e8 => stepN R10 e8 fun _ =>
  let R11 := e8 :: R10
  E56.all fun e6 => stepN R7 e6 fun r6 =>
  E56.all fun e5 => stepN (e6 :: R7) e5 fun r5 =>
  let tc := absDiff (r5 + 5) (r6 + 6)
  Tl.all fun t2 => stepN R11 t2 fun rt2 =>
  (rt2 + 2 != tc) ||
  let R12 := t2 :: R11
  Tl.all fun t3 => stepN R12 t3 fun rt3 =>
  (rt3 != r2 + 3) ||
  let R13 := t3 :: R12
  E2.all fun e1 => stepN [] e1 fun r1 =>
  E2.all fun e0 => stepN [e1] e0 fun r0 =>
  let ta := absDiff (r0 + 2) (r1 + 3)
  Tl.all fun t4 => stepN R13 t4 fun rt4 =>
  (rt4 != ta) ||
  leaf [e0, e1, e2, e3, e4, e5, e6, e7, e8] [t0, t1, t2, t3, t4]

/-- **Soundness of `tag87Search`.** If `tag87Search Gl Tl leaf = true`, then every closed-form
arrangement `(a, b)` with openings in `Gl` and tags in `Tl` satisfies `leaf`. -/
theorem tag87Search_sound {Gl Tl : List ℕ} {leaf : List ℕ → List ℕ → Bool}
    (hS : tag87Search Gl Tl leaf = true) {a : Fin 9 → ℕ} {b : Fin 5 → ℕ}
    (ha : ∀ i, a i ∈ Gl) (hb : ∀ k, b k ∈ Tl) (hc : Tag87Closed a b) :
    leaf [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8] [b 0, b 1, b 2, b 3, b 4] = true := by
  obtain ⟨n0, n4, n3, n2, nb0, n7, n6, n5, nb1, n8, nb2, nb3, nb4, c0, c1, c2, c3, c4⟩ := hc
  have hE2n : [a 0, a 1].Nodup := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at n0
    simp [n0]
  obtain ⟨E2, hE2p, hE2s⟩ := List.subperm_of_subset hE2n (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ha _)
  have hE2 : E2 ∈ Gl.sublistsLen 2 :=
    List.mem_sublistsLen.mpr ⟨hE2s, by simp [hE2p.length_eq]⟩
  have hP3 : (a 4 :: E2).Perm [a 4, a 0, a 1] := hE2p.cons (a 4)
  have hP4 : (a 3 :: a 4 :: E2).Perm [a 3, a 4, a 0, a 1] := hP3.cons (a 3)
  have hP5 : (a 2 :: a 3 :: a 4 :: E2).Perm [a 2, a 3, a 4, a 0, a 1] := hP4.cons (a 2)
  have hP6 := hP5.cons (b 0)
  have hmemGl1 : ∀ x, x ∈ Gl → x ∉ [a 0, a 1] →
      x ∈ Gl.filter (fun y => !E2.contains y) := by
    intro x hx hnot
    refine List.mem_filter.mpr ⟨hx, ?_⟩
    have : x ∉ E2 := fun hm => hnot (hE2p.mem_iff.mp hm)
    simpa [List.contains_iff_mem] using this
  have hmemGl2 : ∀ x, x ∈ Gl → x ∉ [a 2, a 3, a 4, a 0, a 1] →
      x ∈ (Gl.filter fun y => !E2.contains y).filter
        (fun y => y != a 4 && y != a 3 && y != a 2) := by
    intro x hx hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    refine List.mem_filter.mpr ⟨hmemGl1 x hx (by simp [hnot.2.2.2]), ?_⟩
    simp [hnot.1, hnot.2.1, hnot.2.2.1]
  have ha3_not2 : a 3 ∉ [a 0, a 1] := fun hm => n3 (List.mem_cons_of_mem _ hm)
  have ha2_not2 : a 2 ∉ [a 0, a 1] :=
    fun hm => n2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have ha7_not5 : a 7 ∉ [a 2, a 3, a 4, a 0, a 1] := fun hm => n7 (List.mem_cons_of_mem _ hm)
  have ha6_not5 : a 6 ∉ [a 2, a 3, a 4, a 0, a 1] :=
    fun hm => n6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have ha5_not5 : a 5 ∉ [a 2, a 3, a 4, a 0, a 1] :=
    fun hm => n5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
  have ha8_not5 : a 8 ∉ [a 2, a 3, a 4, a 0, a 1] :=
    fun hm => n8 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))))
  have hmemGl3 : ∀ x, x ∈ Gl → x ∉ [a 7, b 0, a 2, a 3, a 4, a 0, a 1] →
      x ∈ ((Gl.filter fun y => !E2.contains y).filter
        (fun y => y != a 4 && y != a 3 && y != a 2)).filter (fun y => y != a 7) := by
    intro x hx hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    refine List.mem_filter.mpr ⟨hmemGl2 x hx (by simp [hnot.2.2]), ?_⟩
    simp [hnot.1]
  have ha5_not7 : a 5 ∉ [a 7, b 0, a 2, a 3, a 4, a 0, a 1] :=
    fun hm => n5 (List.mem_cons_of_mem _ hm)
  have ha8_not7 : a 8 ∉ [a 7, b 0, a 2, a 3, a 4, a 0, a 1] :=
    fun hm => n8 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
  have hE56n : [a 5, a 6].Nodup := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n5
    simp [n5.1]
  obtain ⟨E56, hE56p, hE56s⟩ := List.subperm_of_subset hE56n (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hmemGl3 (a 5) (ha 5) ha5_not7
    · exact hmemGl3 (a 6) (ha 6) n6)
  have hE56 : E56 ∈ (((Gl.filter fun y => !E2.contains y).filter
      (fun y => y != a 4 && y != a 3 && y != a 2)).filter (fun y => y != a 7)).sublistsLen 2 :=
    List.mem_sublistsLen.mpr ⟨hE56s, by simp [hE56p.length_eq]⟩
  have hP9 : (E56 ++ a 7 :: b 0 :: a 2 :: a 3 :: a 4 :: E2).Perm
      [a 5, a 6, a 7, b 0, a 2, a 3, a 4, a 0, a 1] :=
    hE56p.append (hP6.cons (a 7))
  have hP10 := hP9.cons (b 1)
  have hP11 := hP10.cons (a 8)
  have hP12 := hP11.cons (b 2)
  have hP13 := hP12.cons (b 3)
  have bool_or_elim : ∀ {c k : Bool}, (c || k) = true → c = false → k = true := by
    intro c k h hc; simpa [hc] using h
  have s1 := List.all_eq_true.mp hS E2 hE2
  have s2 := stepN_elim (List.all_eq_true.mp s1 (a 4) (hmemGl1 (a 4) (ha 4) n4))
    (by rw [hE2p.mem_iff]; exact n4)
  have s3 := stepN_elim (List.all_eq_true.mp s2 (a 3) (hmemGl1 (a 3) (ha 3) ha3_not2))
    (by rw [hP3.mem_iff]; exact n3)
  have hd34_ge : decide (absDiff (nIdx (a 4 :: E2) (a 3) + 5) (nIdx E2 (a 4) + 6) < 2) = false := by
    rw [decide_eq_false_iff_not, nIdx_perm hP3, nIdx_perm hE2p]; omega
  have s4 := bool_or_elim s3 hd34_ge
  have hb0_not4 : b 0 ∉ [a 3, a 4, a 0, a 1] := fun hm => nb0 (List.mem_cons_of_mem _ hm)
  have s5 := stepN_elim (List.all_eq_true.mp s4 (b 0) (hb 0)) (by rw [hP4.mem_iff]; exact hb0_not4)
  have hbase0 : nIdx (a 3 :: a 4 :: E2) (b 0) + 2
        = absDiff (nIdx (a 4 :: E2) (a 3) + 5) (nIdx E2 (a 4) + 6) ∨
      nIdx (a 3 :: a 4 :: E2) (b 0) + 1
        = absDiff (nIdx (a 4 :: E2) (a 3) + 5) (nIdx E2 (a 4) + 6) := by
    rw [nIdx_perm hP4, nIdx_perm hP3, nIdx_perm hE2p]
    rcases nIdx_cons_eq (a 2) [a 3, a 4, a 0, a 1] (b 0) with h | h <;> omega
  have hpre0 : ((nIdx (a 3 :: a 4 :: E2) (b 0) + 2 !=
        absDiff (nIdx (a 4 :: E2) (a 3) + 5) (nIdx E2 (a 4) + 6)) &&
      (nIdx (a 3 :: a 4 :: E2) (b 0) + 1 !=
        absDiff (nIdx (a 4 :: E2) (a 3) + 5) (nIdx E2 (a 4) + 6))) = false := by
    rcases hbase0 with h | h <;> simp [h]
  have s6 := bool_or_elim s5 hpre0
  have s7 := stepN_elim (List.all_eq_true.mp s6 (a 2) (hmemGl1 (a 2) (ha 2) ha2_not2))
    (by rw [hP4.mem_iff]; exact n2)
  have s8 := stepN_elim s7 (by rw [hP5.mem_iff]; exact nb0)
  have s9 := guard_elim s8 (by rw [nIdx_perm hP5, nIdx_perm hP3, nIdx_perm hE2p]; exact c0)
  have s10 := stepN_elim (List.all_eq_true.mp s9 (a 7) (hmemGl2 (a 7) (ha 7) ha7_not5))
    (by rw [hP6.mem_iff]; exact n7)
  have hb1_not7 : b 1 ∉ [a 7, b 0, a 2, a 3, a 4, a 0, a 1] :=
    fun hm => nb1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have s10a := stepN_elim (List.all_eq_true.mp s10 (b 1) (hb 1))
    (by rw [(hP6.cons (a 7)).mem_iff]; exact hb1_not7)
  have hbase1 : (decide (nIdx (a 7 :: b 0 :: a 2 :: a 3 :: a 4 :: E2) (b 1) <
        nIdx (b 0 :: a 2 :: a 3 :: a 4 :: E2) (a 7) + 3) ||
      decide (nIdx (b 0 :: a 2 :: a 3 :: a 4 :: E2) (a 7) + 5 <
        nIdx (a 7 :: b 0 :: a 2 :: a 3 :: a 4 :: E2) (b 1))) = false := by
    rw [nIdx_perm (hP6.cons (a 7)), nIdx_perm hP6]
    have h1 := nIdx_cons_bounds (a 5) (a 6 :: a 7 :: b 0 :: a 2 :: a 3 :: a 4 :: a 0 :: a 1 :: []) (b 1)
    have h2 := nIdx_cons_bounds (a 6) (a 7 :: b 0 :: a 2 :: a 3 :: a 4 :: a 0 :: a 1 :: []) (b 1)
    have hlo : ¬ (nIdx [a 7, b 0, a 2, a 3, a 4, a 0, a 1] (b 1) <
        nIdx [b 0, a 2, a 3, a 4, a 0, a 1] (a 7) + 3) := by omega
    have hhi : ¬ (nIdx [b 0, a 2, a 3, a 4, a 0, a 1] (a 7) + 5 <
        nIdx [a 7, b 0, a 2, a 3, a 4, a 0, a 1] (b 1)) := by omega
    simp [hlo, hhi]
  have s10b := bool_or_elim s10a hbase1
  have s11 := List.all_eq_true.mp s10b E56 hE56
  have s12 := stepN_elim s11 (by rw [hP9.mem_iff]; exact nb1)
  have s13 := guard_elim s12 (by rw [nIdx_perm hP9, nIdx_perm hP6]; exact c1)
  have s14 := stepN_elim (List.all_eq_true.mp s13 (a 8) (hmemGl3 (a 8) (ha 8) ha8_not7))
    (by rw [hP10.mem_iff]; exact n8)
  have s15 := stepN_elim (List.all_eq_true.mp s14 (a 6) (hE56p.mem_iff.mpr (by simp)))
    (by rw [(hP6.cons (a 7)).mem_iff]; exact n6)
  have s16 := stepN_elim (List.all_eq_true.mp s15 (a 5) (hE56p.mem_iff.mpr (by simp)))
    (by rw [((hP6.cons (a 7)).cons (a 6)).mem_iff]; exact n5)
  have s17 := stepN_elim (List.all_eq_true.mp s16 (b 2) (hb 2)) (by rw [hP11.mem_iff]; exact nb2)
  have s18 := guard_elim s17
    (by rw [nIdx_perm hP11, nIdx_perm ((hP6.cons (a 7)).cons (a 6)), nIdx_perm (hP6.cons (a 7))]
        exact c2)
  have s19 := stepN_elim (List.all_eq_true.mp s18 (b 3) (hb 3)) (by rw [hP12.mem_iff]; exact nb3)
  have s20 := guard_elim s19 (by rw [nIdx_perm hP12, nIdx_perm hP4]; exact c3)
  have s21 := stepN_elim (List.all_eq_true.mp s20 (a 1) (hE2p.mem_iff.mpr (by simp)))
    List.not_mem_nil
  have s22 := stepN_elim (List.all_eq_true.mp s21 (a 0) (hE2p.mem_iff.mpr (by simp))) n0
  have s23 := stepN_elim (List.all_eq_true.mp s22 (b 4) (hb 4)) (by rw [hP13.mem_iff]; exact nb4)
  exact guard_elim s23 (by rw [nIdx_perm hP13, nIdx_nil]; exact c4)

/-- The values of a `tags-87` arrangement pair `(f, g)` as lists of naturals. -/
def pairVals87 {N : ℕ} (p : (Fin 9 → Fin N) × (Fin 5 → Fin N)) : List ℕ × List ℕ :=
  (List.ofFn fun i => (p.1 i).val, List.ofFn fun k => (p.2 k).val)

theorem pairVals87_injective {N : ℕ} : Function.Injective (pairVals87 (N := N)) := by
  rintro ⟨f, g⟩ ⟨f', g'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e1 := List.ofFn_injective h1
  have e2 := List.ofFn_injective h2
  exact Prod.ext (funext fun i => Fin.ext (congrFun e1 i)) (funext fun k => Fin.ext (congrFun e2 k))

/-- **Exact arrangement count from `tag87Search`.** If the search finds no accepted pair outside
`L`, every pair in `L` is a valid arrangement, and `L` has no duplicates, then
`tag87ArrangementCount N G Tg = L.length`. -/
theorem tag87ArrangementCount_eq_of_search {N : ℕ} {G Tg : Finset (Fin N)} (Gl Tl : List ℕ)
    (L : List ((Fin 9 → Fin N) × (Fin 5 → Fin N)))
    (hG : ∀ x ∈ G, x.val ∈ Gl) (hT : ∀ x ∈ Tg, x.val ∈ Tl)
    (hS : tag87Search Gl Tl (fun es ts => (L.map pairVals87).contains (es, ts)) = true)
    (hL : ∀ p ∈ L, IsTag87Arrangement N G Tg p.1 p.2) (hnd : (L.map pairVals87).Nodup) :
    tag87ArrangementCount N G Tg = L.length := by
  have hset : (univ.filter fun p : (Fin 9 → Fin N) × (Fin 5 → Fin N) =>
      IsTag87Arrangement N G Tg p.1 p.2) = L.toFinset := by
    ext p
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨-, himg, -, hTg, hacc⟩
      obtain ⟨w, rest, hrun⟩ := tag87Accepts_iff.mp hacc
      have hs := tag87Search_sound hS
        (fun i => hG _ (himg ▸ mem_image_of_mem _ (mem_univ i))) (fun k => hT _ (hTg k))
        (tag87Closed_of_run hrun)
      have hm : pairVals87 p ∈ L.map pairVals87 := by
        simpa [pairVals87, List.ofFn_succ] using hs
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
      exact pairVals87_injective hqp ▸ hq
    · exact hL p
  rw [tag87ArrangementCount, hset, List.toFinset_card_of_nodup (List.Nodup.of_map _ hnd)]

end Tag87ClosedAndSearch


/-! ### Cross-check vectors against `src/tags_87.rs`

Vectors 1 to 12 are the first 12 draws of `random.Random(87).sample(range(84), 9)`.
Vector 13 is the first draw from `random.Random(2026)` with `μ ≥ 3` (`μ = 4`, where Rust
`arrangements_cap2` saturates at `2`).

Every vector below matches `eval_schedule`, `entries_of`, and `arrangements_cap2` in
`src/tags_87.rs` and is verified directly in the Lean kernel. -/

section CrossCheck

/-- Helper: when `tag87Eval` returns `none`, no tag vector is accepted by `Tag87Accepts`. -/
theorem not_tag87Accepts_of_eval_none {N : ℕ} {es : Fin 9 → Fin N}
    (h : tag87Eval (List.finRange N) es = none) (ts : Fin 5 → Fin N) :
    ¬ Tag87Accepts N es ts := by
  intro hacc
  obtain ⟨w, rest, hrun⟩ := tag87Accepts_iff.mp hacc
  have he := tag87Eval_of_tag87PoolRun hrun
  rw [h] at he
  cases he

/-- Helper: construct `IsTag87Arrangement` from `Tag87Accepts` and pure index membership,
avoiding `Finset` equality reduction in `decide`. -/
theorem isTag87Arrangement_of_vec {N : ℕ} {v f : Fin 9 → Fin N} {tv g : Fin 5 → Fin N}
    (hv : Function.Injective v)
    (hf : ∀ i : Fin 9, ∃ j : Fin 9, v j = f i)
    (hg : ∀ k : Fin 5, ∃ j : Fin 5, tv j = g k)
    (hacc : Tag87Accepts N f g) :
    IsTag87Arrangement N (univ.image v) (univ.image tv) f g := by
  refine ⟨injective_of_tag87Accepts hacc, ?_, injective_tags_of_tag87Accepts hacc, ?_, hacc⟩
  · refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj⟩ := hf i
      exact mem_image.mpr ⟨j, mem_univ j, hj⟩
    · rw [card_gates_of_tag87Accepts hacc, card_image_of_injective _ hv, card_univ,
        Fintype.card_fin]
  · intro k
    obtain ⟨j, hj⟩ := hg k
    exact mem_image.mpr ⟨j, mem_univ j, hj⟩

/-- Vector 1: `tags = [21, 46, 45, 79, 7]`, `w = [20, 27, 69, 18, 39, 41, 80, 43, 17]`, `μ = 2`. -/
def tag87Vec01 : Fin 9 → Fin 84 := ![18, 24, 69, 13, 35, 42, 81, 41, 15]
def tag87Vec01Tags : Fin 5 → Fin 84 := ![21, 46, 45, 79, 7]

theorem tag87Vec01_run :
    (tag87PoolRun (List.finRange 84) tag87Vec01 tag87Vec01Tags).map (fun r => List.ofFn r.1)
      = some [20, 27, 69, 18, 39, 41, 80, 43, 17] := by decide +kernel

theorem tag87Vec01_accepts : Tag87Accepts 84 tag87Vec01 tag87Vec01Tags := by decide +kernel

theorem tag87Vec01_count :
    tag87ArrangementCount 84 (univ.image tag87Vec01) (univ.image tag87Vec01Tags) = 2 := by
  have hv := injective_of_tag87Accepts tag87Vec01_accepts
  have p1 : IsTag87Arrangement 84 (univ.image tag87Vec01) (univ.image tag87Vec01Tags)
      ![18, 24, 69, 13, 35, 42, 81, 41, 15] ![21, 46, 45, 79, 7] :=
    isTag87Arrangement_self tag87Vec01_accepts
  have p2 : IsTag87Arrangement 84 (univ.image tag87Vec01) (univ.image tag87Vec01Tags)
      ![24, 15, 69, 13, 35, 42, 81, 41, 18] ![21, 46, 45, 79, 7] :=
    isTag87Arrangement_of_vec hv (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine tag87ArrangementCount_eq_of_search [18, 24, 69, 13, 35, 42, 81, 41, 15] [21, 46, 45, 79, 7]
    [(![18, 24, 69, 13, 35, 42, 81, 41, 15], ![21, 46, 45, 79, 7]),
     (![24, 15, 69, 13, 35, 42, 81, 41, 18], ![21, 46, 45, 79, 7])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

/-- Vector 2: `tags = [36, 13, 2, 44, 54]`, `w = [47, 4, 37, 51, 16, 61, 64, 14, 24]`, `μ = 1`. -/
def tag87Vec02 : Fin 9 → Fin 84 := ![46, 1, 35, 49, 11, 63, 65, 8, 25]
def tag87Vec02Tags : Fin 5 → Fin 84 := ![36, 13, 2, 44, 54]

theorem tag87Vec02_run :
    (tag87PoolRun (List.finRange 84) tag87Vec02 tag87Vec02Tags).map (fun r => List.ofFn r.1)
      = some [47, 4, 37, 51, 16, 61, 64, 14, 24] := by decide +kernel

theorem tag87Vec02_accepts : Tag87Accepts 84 tag87Vec02 tag87Vec02Tags := by decide +kernel

theorem tag87Vec02_count :
    tag87ArrangementCount 84 (univ.image tag87Vec02) (univ.image tag87Vec02Tags) = 1 :=
  tag87ArrangementCount_eq_of_search [46, 1, 35, 49, 11, 63, 65, 8, 25] [36, 13, 2, 44, 54]
    [(tag87Vec02, tag87Vec02Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTag87Arrangement_self tag87Vec02_accepts) (by decide +kernel)

/-- Vector 3: `tags = [28, 59, 31, 82, 8]`, `w = [33, 26, 71, 15, 43, 8, 37, 55, 50]`, `μ = 1`. -/
def tag87Vec03 : Fin 9 → Fin 84 := ![32, 23, 71, 10, 39, 3, 35, 53, 55]
def tag87Vec03Tags : Fin 5 → Fin 84 := ![28, 59, 31, 82, 8]

theorem tag87Vec03_run :
    (tag87PoolRun (List.finRange 84) tag87Vec03 tag87Vec03Tags).map (fun r => List.ofFn r.1)
      = some [33, 26, 71, 15, 43, 8, 37, 55, 50] := by decide +kernel

theorem tag87Vec03_accepts : Tag87Accepts 84 tag87Vec03 tag87Vec03Tags := by decide +kernel

theorem tag87Vec03_count :
    tag87ArrangementCount 84 (univ.image tag87Vec03) (univ.image tag87Vec03Tags) = 1 :=
  tag87ArrangementCount_eq_of_search [32, 23, 71, 10, 39, 3, 35, 53, 55] [28, 59, 31, 82, 8]
    [(tag87Vec03, tag87Vec03Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTag87Arrangement_self tag87Vec03_accepts) (by decide +kernel)

/-- Vector 4: `tags = [15, 79, 10, 32, 19]`, `w = [43, 60, 29, 47, 30, 73, 61, 74, 69]`, `μ = 1`. -/
def tag87Vec04 : Fin 9 → Fin 84 := ![41, 57, 26, 44, 24, 76, 61, 73, 74]
def tag87Vec04Tags : Fin 5 → Fin 84 := ![15, 79, 10, 32, 19]

theorem tag87Vec04_run :
    (tag87PoolRun (List.finRange 84) tag87Vec04 tag87Vec04Tags).map (fun r => List.ofFn r.1)
      = some [43, 60, 29, 47, 30, 73, 61, 74, 69] := by decide +kernel

theorem tag87Vec04_accepts : Tag87Accepts 84 tag87Vec04 tag87Vec04Tags := by decide +kernel

theorem tag87Vec04_count :
    tag87ArrangementCount 84 (univ.image tag87Vec04) (univ.image tag87Vec04Tags) = 1 :=
  tag87ArrangementCount_eq_of_search [41, 57, 26, 44, 24, 76, 61, 73, 74] [15, 79, 10, 32, 19]
    [(tag87Vec04, tag87Vec04Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTag87Arrangement_self tag87Vec04_accepts) (by decide +kernel)

/-- Vector 5: `tags = [24, 80, 39, 47, 40]`, `w = [38, 7, 38, 17, 41, 41, 8, 75, 32]`, `μ = 1`. -/
def tag87Vec05 : Fin 9 → Fin 84 := ![37, 4, 38, 13, 36, 43, 2, 74, 33]
def tag87Vec05Tags : Fin 5 → Fin 84 := ![24, 80, 39, 47, 40]

theorem tag87Vec05_run :
    (tag87PoolRun (List.finRange 84) tag87Vec05 tag87Vec05Tags).map (fun r => List.ofFn r.1)
      = some [38, 7, 38, 17, 41, 41, 8, 75, 32] := by decide +kernel

theorem tag87Vec05_accepts : Tag87Accepts 84 tag87Vec05 tag87Vec05Tags := by decide +kernel

theorem tag87Vec05_count :
    tag87ArrangementCount 84 (univ.image tag87Vec05) (univ.image tag87Vec05Tags) = 1 :=
  tag87ArrangementCount_eq_of_search [37, 4, 38, 13, 36, 43, 2, 74, 33] [24, 80, 39, 47, 40]
    [(tag87Vec05, tag87Vec05Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTag87Arrangement_self tag87Vec05_accepts) (by decide +kernel)

/-- Vector 6: `tags = [9, 44, 69, 12, 21]`, `w = [62, 79, 11, 83, 73, 17, 80, 44, 59]`, `μ = 1`. -/
def tag87Vec06 : Fin 9 → Fin 84 := ![60, 76, 7, 81, 68, 14, 80, 39, 62]
def tag87Vec06Tags : Fin 5 → Fin 84 := ![9, 44, 69, 12, 21]

theorem tag87Vec06_run :
    (tag87PoolRun (List.finRange 84) tag87Vec06 tag87Vec06Tags).map (fun r => List.ofFn r.1)
      = some [62, 79, 11, 83, 73, 17, 80, 44, 59] := by decide +kernel

theorem tag87Vec06_accepts : Tag87Accepts 84 tag87Vec06 tag87Vec06Tags := by decide +kernel

theorem tag87Vec06_count :
    tag87ArrangementCount 84 (univ.image tag87Vec06) (univ.image tag87Vec06Tags) = 1 :=
  tag87ArrangementCount_eq_of_search [60, 76, 7, 81, 68, 14, 80, 39, 62] [9, 44, 69, 12, 21]
    [(tag87Vec06, tag87Vec06Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTag87Arrangement_self tag87Vec06_accepts) (by decide +kernel)

/-- Vector 7: `tags = [30, 20, 29, 64, 67]`, `w = [27, 83, 55, 38, 8, 68, 41, 22, 44]`, `μ = 1`. -/
def tag87Vec07 : Fin 9 → Fin 84 := ![25, 80, 54, 35, 2, 70, 40, 16, 48]
def tag87Vec07Tags : Fin 5 → Fin 84 := ![30, 20, 29, 64, 67]

theorem tag87Vec07_run :
    (tag87PoolRun (List.finRange 84) tag87Vec07 tag87Vec07Tags).map (fun r => List.ofFn r.1)
      = some [27, 83, 55, 38, 8, 68, 41, 22, 44] := by decide +kernel

theorem tag87Vec07_accepts : Tag87Accepts 84 tag87Vec07 tag87Vec07Tags := by decide +kernel

theorem tag87Vec07_count :
    tag87ArrangementCount 84 (univ.image tag87Vec07) (univ.image tag87Vec07Tags) = 1 :=
  tag87ArrangementCount_eq_of_search [25, 80, 54, 35, 2, 70, 40, 16, 48] [30, 20, 29, 64, 67]
    [(tag87Vec07, tag87Vec07Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTag87Arrangement_self tag87Vec07_accepts) (by decide +kernel)

/-- Vector 8: `eval_schedule` returns `none` (immediate tag collides with a later opening). -/
def tag87Vec08 : Fin 9 → Fin 84 := ![36, 38, 49, 29, 73, 80, 44, 31, 42]

theorem tag87Vec08_reject :
    tag87Eval (List.finRange 84) tag87Vec08 = none := by decide +kernel

theorem tag87Vec08_no_tags (ts : Fin 5 → Fin 84) : ¬ Tag87Accepts 84 tag87Vec08 ts :=
  not_tag87Accepts_of_eval_none tag87Vec08_reject ts

/-- Vector 9: `tags = [4, 34, 16, 10, 11]`, `w = [25, 17, 9, 35, 41, 44, 29, 31, 62]`, `μ = 3`
(where Rust `arrangements_cap2` saturates at `2`). -/
def tag87Vec09 : Fin 9 → Fin 84 := ![24, 14, 5, 32, 37, 47, 27, 28, 69]
def tag87Vec09Tags : Fin 5 → Fin 84 := ![4, 34, 16, 10, 11]

theorem tag87Vec09_run :
    (tag87PoolRun (List.finRange 84) tag87Vec09 tag87Vec09Tags).map (fun r => List.ofFn r.1)
      = some [25, 17, 9, 35, 41, 44, 29, 31, 62] := by decide +kernel

theorem tag87Vec09_accepts : Tag87Accepts 84 tag87Vec09 tag87Vec09Tags := by decide +kernel
private theorem tag87Vec09_accepts2 :
    Tag87Accepts 84 ![24, 14, 5, 32, 47, 37, 27, 28, 69] ![16, 34, 4, 10, 11] := by decide +kernel
private theorem tag87Vec09_accepts3 :
    Tag87Accepts 84 ![37, 47, 5, 32, 24, 28, 14, 27, 69] ![4, 34, 10, 11, 16] := by decide +kernel

theorem tag87Vec09_count :
    tag87ArrangementCount 84 (univ.image tag87Vec09) (univ.image tag87Vec09Tags) = 3 := by
  have hv := injective_of_tag87Accepts tag87Vec09_accepts
  have p1 : IsTag87Arrangement 84 (univ.image tag87Vec09) (univ.image tag87Vec09Tags)
      ![24, 14, 5, 32, 37, 47, 27, 28, 69] ![4, 34, 16, 10, 11] :=
    isTag87Arrangement_self tag87Vec09_accepts
  have p2 : IsTag87Arrangement 84 (univ.image tag87Vec09) (univ.image tag87Vec09Tags)
      ![24, 14, 5, 32, 47, 37, 27, 28, 69] ![16, 34, 4, 10, 11] :=
    isTag87Arrangement_of_vec hv (by decide +kernel) (by decide +kernel) tag87Vec09_accepts2
  have p3 : IsTag87Arrangement 84 (univ.image tag87Vec09) (univ.image tag87Vec09Tags)
      ![37, 47, 5, 32, 24, 28, 14, 27, 69] ![4, 34, 10, 11, 16] :=
    isTag87Arrangement_of_vec hv (by decide +kernel) (by decide +kernel) tag87Vec09_accepts3
  refine tag87ArrangementCount_eq_of_search [24, 14, 5, 32, 37, 47, 27, 28, 69] [4, 34, 16, 10, 11]
    [(![24, 14, 5, 32, 37, 47, 27, 28, 69], ![4, 34, 16, 10, 11]),
     (![24, 14, 5, 32, 47, 37, 27, 28, 69], ![16, 34, 4, 10, 11]),
     (![37, 47, 5, 32, 24, 28, 14, 27, 69], ![4, 34, 10, 11, 16])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

/-- Vector 10: `tags = [11, 8, 12, 28, 17]`, `w = [55, 42, 23, 56, 69, 33, 44, 11, 25]`, `μ = 3`. -/
def tag87Vec10 : Fin 9 → Fin 84 := ![54, 39, 19, 52, 65, 31, 42, 4, 26]
def tag87Vec10Tags : Fin 5 → Fin 84 := ![11, 8, 12, 28, 17]

theorem tag87Vec10_run :
    (tag87PoolRun (List.finRange 84) tag87Vec10 tag87Vec10Tags).map (fun r => List.ofFn r.1)
      = some [55, 42, 23, 56, 69, 33, 44, 11, 25] := by decide +kernel

theorem tag87Vec10_accepts : Tag87Accepts 84 tag87Vec10 tag87Vec10Tags := by decide +kernel
private theorem tag87Vec10_accepts2 :
    Tag87Accepts 84 ![65, 54, 19, 39, 52, 26, 42, 4, 31] ![12, 8, 17, 28, 11] := by decide +kernel
private theorem tag87Vec10_accepts3 :
    Tag87Accepts 84 ![42, 54, 19, 52, 65, 39, 26, 4, 31] ![11, 8, 12, 28, 17] := by decide +kernel

theorem tag87Vec10_count :
    tag87ArrangementCount 84 (univ.image tag87Vec10) (univ.image tag87Vec10Tags) = 3 := by
  have hv := injective_of_tag87Accepts tag87Vec10_accepts
  have p1 : IsTag87Arrangement 84 (univ.image tag87Vec10) (univ.image tag87Vec10Tags)
      ![54, 39, 19, 52, 65, 31, 42, 4, 26] ![11, 8, 12, 28, 17] :=
    isTag87Arrangement_self tag87Vec10_accepts
  have p2 : IsTag87Arrangement 84 (univ.image tag87Vec10) (univ.image tag87Vec10Tags)
      ![65, 54, 19, 39, 52, 26, 42, 4, 31] ![12, 8, 17, 28, 11] :=
    isTag87Arrangement_of_vec hv (by decide +kernel) (by decide +kernel) tag87Vec10_accepts2
  have p3 : IsTag87Arrangement 84 (univ.image tag87Vec10) (univ.image tag87Vec10Tags)
      ![42, 54, 19, 52, 65, 39, 26, 4, 31] ![11, 8, 12, 28, 17] :=
    isTag87Arrangement_of_vec hv (by decide +kernel) (by decide +kernel) tag87Vec10_accepts3
  refine tag87ArrangementCount_eq_of_search [54, 39, 19, 52, 65, 31, 42, 4, 26] [11, 8, 12, 28, 17]
    [(![54, 39, 19, 52, 65, 31, 42, 4, 26], ![11, 8, 12, 28, 17]),
     (![65, 54, 19, 39, 52, 26, 42, 4, 31], ![12, 8, 17, 28, 11]),
     (![42, 54, 19, 52, 65, 39, 26, 4, 31], ![11, 8, 12, 28, 17])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

/-- Vector 11: `tags = [2, 72, 17, 10, 32]`, `w = [45, 21, 7, 79, 83, 6, 20, 69, 3]`, `μ = 1`. -/
def tag87Vec11 : Fin 9 → Fin 84 := ![44, 18, 3, 76, 79, 1, 16, 66, 0]
def tag87Vec11Tags : Fin 5 → Fin 84 := ![2, 72, 17, 10, 32]

theorem tag87Vec11_run :
    (tag87PoolRun (List.finRange 84) tag87Vec11 tag87Vec11Tags).map (fun r => List.ofFn r.1)
      = some [45, 21, 7, 79, 83, 6, 20, 69, 3] := by decide +kernel

theorem tag87Vec11_accepts : Tag87Accepts 84 tag87Vec11 tag87Vec11Tags := by decide +kernel

theorem tag87Vec11_count :
    tag87ArrangementCount 84 (univ.image tag87Vec11) (univ.image tag87Vec11Tags) = 1 :=
  tag87ArrangementCount_eq_of_search [44, 18, 3, 76, 79, 1, 16, 66, 0] [2, 72, 17, 10, 32]
    [(tag87Vec11, tag87Vec11Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTag87Arrangement_self tag87Vec11_accepts) (by decide +kernel)

/-- Vector 12: `tags = [1, 51, 41, 32, 72]`, `w = [6, 66, 29, 47, 44, 30, 68, 48, 66]`, `μ = 1`. -/
def tag87Vec12 : Fin 9 → Fin 84 := ![4, 63, 26, 44, 39, 28, 69, 46, 73]
def tag87Vec12Tags : Fin 5 → Fin 84 := ![1, 51, 41, 32, 72]

theorem tag87Vec12_run :
    (tag87PoolRun (List.finRange 84) tag87Vec12 tag87Vec12Tags).map (fun r => List.ofFn r.1)
      = some [6, 66, 29, 47, 44, 30, 68, 48, 66] := by decide +kernel

theorem tag87Vec12_accepts : Tag87Accepts 84 tag87Vec12 tag87Vec12Tags := by decide +kernel

theorem tag87Vec12_count :
    tag87ArrangementCount 84 (univ.image tag87Vec12) (univ.image tag87Vec12Tags) = 1 :=
  tag87ArrangementCount_eq_of_search [4, 63, 26, 44, 39, 28, 69, 46, 73] [1, 51, 41, 32, 72]
    [(tag87Vec12, tag87Vec12Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTag87Arrangement_self tag87Vec12_accepts) (by decide +kernel)

/-- Vector 13 (selected, `μ = 4`, where Rust `arrangements_cap2` saturates at `2`):
`tags = [54, 77, 30, 56, 2]`, `w = [46, 48, 49, 67, 15, 46, 16, 72, 63]`. -/
def tag87Vec13 : Fin 9 → Fin 84 := ![44, 45, 48, 65, 9, 43, 11, 71, 68]
def tag87Vec13Tags : Fin 5 → Fin 84 := ![54, 77, 30, 56, 2]

theorem tag87Vec13_run :
    (tag87PoolRun (List.finRange 84) tag87Vec13 tag87Vec13Tags).map (fun r => List.ofFn r.1)
      = some [46, 48, 49, 67, 15, 46, 16, 72, 63] := by decide +kernel

theorem tag87Vec13_accepts : Tag87Accepts 84 tag87Vec13 tag87Vec13Tags := by decide +kernel
private theorem tag87Vec13_accepts2 :
    Tag87Accepts 84 ![44, 45, 65, 68, 9, 43, 11, 48, 71] ![56, 54, 30, 77, 2] := by decide +kernel
private theorem tag87Vec13_accepts3 :
    Tag87Accepts 84 ![43, 44, 48, 65, 9, 45, 11, 71, 68] ![54, 77, 30, 56, 2] := by decide +kernel
private theorem tag87Vec13_accepts4 :
    Tag87Accepts 84 ![43, 44, 65, 68, 9, 45, 11, 48, 71] ![56, 54, 30, 77, 2] := by decide +kernel

theorem tag87Vec13_count :
    tag87ArrangementCount 84 (univ.image tag87Vec13) (univ.image tag87Vec13Tags) = 4 := by
  have hv := injective_of_tag87Accepts tag87Vec13_accepts
  have p1 : IsTag87Arrangement 84 (univ.image tag87Vec13) (univ.image tag87Vec13Tags)
      ![44, 45, 48, 65, 9, 43, 11, 71, 68] ![54, 77, 30, 56, 2] :=
    isTag87Arrangement_self tag87Vec13_accepts
  have p2 : IsTag87Arrangement 84 (univ.image tag87Vec13) (univ.image tag87Vec13Tags)
      ![44, 45, 65, 68, 9, 43, 11, 48, 71] ![56, 54, 30, 77, 2] :=
    isTag87Arrangement_of_vec hv (by decide +kernel) (by decide +kernel) tag87Vec13_accepts2
  have p3 : IsTag87Arrangement 84 (univ.image tag87Vec13) (univ.image tag87Vec13Tags)
      ![43, 44, 48, 65, 9, 45, 11, 71, 68] ![54, 77, 30, 56, 2] :=
    isTag87Arrangement_of_vec hv (by decide +kernel) (by decide +kernel) tag87Vec13_accepts3
  have p4 : IsTag87Arrangement 84 (univ.image tag87Vec13) (univ.image tag87Vec13Tags)
      ![43, 44, 65, 68, 9, 45, 11, 48, 71] ![56, 54, 30, 77, 2] :=
    isTag87Arrangement_of_vec hv (by decide +kernel) (by decide +kernel) tag87Vec13_accepts4
  refine tag87ArrangementCount_eq_of_search [44, 45, 48, 65, 9, 43, 11, 71, 68] [54, 77, 30, 56, 2]
    [(![44, 45, 48, 65, 9, 43, 11, 71, 68], ![54, 77, 30, 56, 2]),
     (![44, 45, 65, 68, 9, 43, 11, 48, 71], ![56, 54, 30, 77, 2]),
     (![43, 44, 48, 65, 9, 45, 11, 71, 68], ![54, 77, 30, 56, 2]),
     (![43, 44, 65, 68, 9, 45, 11, 48, 71], ![56, 54, 30, 77, 2])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

end CrossCheck


/-! ### Forgery bound and secp256k1 targets for `tags-87` -/

section ForgeryBound

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
variable (C : CurveData q E)

open scoped Classical in
/-- **Chained-digest forgery bound for `tags-87`.** With `μ = tag87ArrangementCount N G Tg`,
the accepted digest vectors out of `q^10` number at most
`μ (∏ 4 L_i) q + ∑_i (9)_{i+1} (∏_{j<i} 4 L_j) (excCount (D i)) q^(8 - i)`. -/
theorem relaxed_alpha_tag87 (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} (D : Fin 9 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin 9 → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (9 + 1) → ZMod q =>
        ∃ f : Fin 9 → Fin N, ∃ g : Fin 5 → Fin N, IsTag87Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ tag87ArrangementCount N G Tg * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin 9, Nat.descFactorial 9 ((i : ℕ) + 1)
            * (∏ j : Fin 9, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (9 - 1 - (i : ℕ)) := by
  rw [← tag87OrderCount_eq]
  by_cases hG : G.card = 9
  · have h1 := relaxed_alpha_assign C hq hfr hneg D hL s y0 y1 G
      (univ.filter fun f : Fin 9 → Fin N => ∃ g, IsTag87Arrangement N G Tg f g)
      (fun f hf => by
        obtain ⟨g, hinj, himg, -⟩ := (mem_filter.mp hf).2
        exact ⟨hinj, fun i => himg ▸ mem_image_of_mem _ (mem_univ i)⟩)
    rw [hG] at h1
    refine le_trans (card_le_card ?_) h1
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨f, g, hf, hacc⟩ := hz.2
    exact ⟨mem_univ _, f, mem_filter.mpr ⟨mem_univ _, g, hf⟩, hacc⟩
  · have hempty : (univ.filter fun z : Fin (9 + 1) → ZMod q =>
        ∃ f : Fin 9 → Fin N, ∃ g : Fin 5 → Fin N, IsTag87Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun z _ => ?_
      rintro ⟨f, g, ⟨hinj, himg, -⟩, -⟩
      exact hG (by rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
    rw [hempty, card_empty]
    exact Nat.zero_le _

open scoped Classical in
/-- Probability form of `relaxed_alpha_tag87`. -/
theorem relaxed_alpha_tag87_prob (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} (D : Fin 9 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin 9 → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    ((univ.filter fun z : Fin (9 + 1) → ZMod q =>
        ∃ f : Fin 9 → Fin N, ∃ g : Fin 5 → Fin N, IsTag87Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℚ)
        / (q : ℚ) ^ 10
      ≤ tag87ArrangementCount N G Tg * ∏ i, pD C (D i)
        + ∑ i : Fin 9, (Nat.descFactorial 9 ((i : ℕ) + 1) : ℚ)
            * (∏ j : Fin 9, if j < i then pD C (D j) else 1) * DeltaD C (D i) := by
  rw [← arranged_count_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast relaxed_alpha_tag87 C hq hfr hneg D hL s y0 y1 G Tg) (by positivity)

end ForgeryBound

set_option maxRecDepth 100000 in
/-- **86.994-bit forgery target for `tags-87`** (`tags87D87Sorted = [57, 58, 59×7]`, `μ = 1`):
main term `2^(-87.000)` plus exceptional term `≈ 2^(-94.927)` (dominated by `9 · Δ_57` at the
tightest gate `d = 57`) gives `α ≈ 2^(-86.9941)`, certified as
`2^(-86.995) < α-bound < 2^(-86.994)`. -/
theorem tags87_target_87 :
    arrNum 1 tags87D87Sorted ^ 1000 * 2 ^ 86994 < (secpQ ^ 10) ^ 1000
    ∧ (secpQ ^ 10) ^ 1000 < arrNum 1 tags87D87Sorted ^ 1000 * 2 ^ 86995 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Separate main-term and exceptional-term brackets for `tags-87` (`tags87D87Sorted`, `μ = 1`):
- main term `∏ p_i`: `2^(-87.000) < main < 2^(-86.999)` (`≈ 2^(-87.000000)`),
- exceptional term `∑ (9)_{i+1} (∏_{j<i} p_j) Δ_i`: `2^(-94.928) < exc < 2^(-94.927)`. -/
theorem tags87_terms_87 :
    (arrMain 1 tags87D87Sorted ^ 1000 * 2 ^ 86999 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrMain 1 tags87D87Sorted ^ 1000 * 2 ^ 87000)
    ∧ (arrExc tags87D87Sorted ^ 1000 * 2 ^ 94927 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrExc tags87D87Sorted ^ 1000 * 2 ^ 94928) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **78.994-bit matched-key forgery target for `tags-79-h256-turbo`**
(`tags79TurboDSorted = [58, 58, 59×7]`, `μ = 1`): main term `2^(-79.000)` plus exceptional term
`≈ 2^(-87.027)` gives `α ≈ 2^(-78.994479)`, certified as `2^(-78.995) < α-bound < 2^(-78.994)`. -/
theorem tags79Turbo_target_79 :
    arrNum 1 tags79TurboDSorted ^ 1000 * 2 ^ 78994 < (secpQ ^ 10) ^ 1000
    ∧ (secpQ ^ 10) ^ 1000 < arrNum 1 tags79TurboDSorted ^ 1000 * 2 ^ 78995 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Separate main-term and exceptional-term brackets for `tags-79-h256-turbo`
(`tags79TurboDSorted`, `μ = 1`):
- main term `∏ p_i`: `2^(-79.000) < main < 2^(-78.999)` (`≈ 2^(-79.000000)`),
- exceptional term `∑ (9)_{i+1} (∏_{j<i} p_j) Δ_i`: `2^(-87.027) < exc < 2^(-87.026)`. -/
theorem tags79Turbo_terms_79 :
    (arrMain 1 tags79TurboDSorted ^ 1000 * 2 ^ 78999 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrMain 1 tags79TurboDSorted ^ 1000 * 2 ^ 79000)
    ∧ (arrExc tags79TurboDSorted ^ 1000 * 2 ^ 87026 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrExc tags79TurboDSorted ^ 1000 * 2 ^ 87027) := by decide +kernel

/-- Star-topology matched-key main term for `tags-87-h256` (`μ = 1`, `tags87H256DSorted =
[58, 58, 58, 59×6]`): `q · ∏_i (4 L_i) = q^10 · 2^(-87.000)`. -/
def tags87H256MatchedMain : ℕ :=
  secpQ * ∏ i : Fin 9, 4 * Lmax (tags87H256DSorted i - 28)

/-- Star-topology matched-key exceptional sum for `tags-87-h256` (`tags87H256DSorted`, no `(9)_{k+1}`
factor since the star topology fixes the arrangement `(f, g)` before peeling):
`∑_k (∏_{m<k} 4 L_m) · excNum(D_k) · q^(8-k) ≈ q^10 · 2^(-90.197)` (dominated by `Δ_58`). -/
def tags87H256MatchedExc : ℕ :=
  ∑ k : Fin 9,
    (∏ m : Fin 9, if m < k then 4 * Lmax (tags87H256DSorted m - 28) else 1) *
    excNum (tags87H256DSorted k) * secpQ ^ (8 - k.val)

/-- Star-topology matched-key numerator for `tags-87-h256` (`μ = 1`):
`tags87H256MatchedMain + tags87H256MatchedExc ≈ q^10 · 2^(-86.850685)`. -/
def tags87H256MatchedNum : ℕ := tags87H256MatchedMain + tags87H256MatchedExc

set_option maxRecDepth 100000 in
/-- **86.850-bit star-topology matched-key forgery target for `tags-87-h256`**
(`tags87H256DSorted = [58, 58, 58, 59×6]`, `μ = 1`): main term `2^(-87.000)` plus star-peeling
exceptional term `≈ Δ_58 ≈ 2^(-90.197)` gives `α ≈ 2^(-86.850685)`, certified as
`2^(-86.851) < α-bound < 2^(-86.850)`. -/
theorem tags87H256_target_87 :
    tags87H256MatchedNum ^ 1000 * 2 ^ 86850 < (secpQ ^ 10) ^ 1000
    ∧ (secpQ ^ 10) ^ 1000 < tags87H256MatchedNum ^ 1000 * 2 ^ 86851 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Separate main-term and star-peeling exceptional-term brackets for `tags-87-h256`
(`tags87H256DSorted`, `μ = 1`):
- main term `∏ p_i`: `2^(-87.000) < main < 2^(-86.999)` (`≈ 2^(-87.000000)`),
- star exceptional term `∑ (∏_{m<k} p_m) Δ_k`: `2^(-90.198) < exc < 2^(-90.197)`. -/
theorem tags87H256_terms_87 :
    (tags87H256MatchedMain ^ 1000 * 2 ^ 86999 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < tags87H256MatchedMain ^ 1000 * 2 ^ 87000)
    ∧ (tags87H256MatchedExc ^ 1000 * 2 ^ 90197 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < tags87H256MatchedExc ^ 1000 * 2 ^ 90198) := by decide +kernel

set_option maxRecDepth 100000 in
/-- Chained-digest `arrNum 1` reference bracket for `tags87H256DSorted = [58, 58, 58, 59×6]`
(`μ = 1`): with the chained-digest `(9)_{i+1}` factor, `9 · Δ_58 ≈ 2^(-87.027)` adds to
`main = 2^(-87.000)` giving `2^(-86.014) < arrNum 1 / q^10 < 2^(-86.013)`. The star topology
avoids `(9)_{i+1}` and achieves `tags87H256_target_87` (`< 2^(-86.850)` matched,
`< 2^(-86.843)` unconditional all-18-key). -/
theorem tags87H256_chained_target_86 :
    arrNum 1 tags87H256DSorted ^ 1000 * 2 ^ 86013 < (secpQ ^ 10) ^ 1000
    ∧ (secpQ ^ 10) ^ 1000 < arrNum 1 tags87H256DSorted ^ 1000 * 2 ^ 86014 := by decide +kernel

section Model

variable [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]

open scoped Classical in
/-- secp256k1 forgery bound for the `tags-87` lock. -/
theorem tag87_secp (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {N : ℕ} (D : Fin 9 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin N, ∃ g : Fin 5 → Fin N, IsTag87Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ arrNum (tag87ArrangementCount N G Tg) D := by
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < secpQ := by
    intro i
    rw [hr, derLen_secpR, he]; exact two_Lmax_lt_secpQ (hD i)
  have hfr := C.fiber_r secpQ_ne_two (by rw [hc, hr]; exact secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, neg_r_val C hr]; exact secpR_ge.2
  have h := relaxed_alpha_tag87 C secpQ_ne_two hfr hneg D hL s y0 y1 G Tg
  simp only [hr, derLen_secpR, he, excCount_secp C hr hc] at h
  exact h

open scoped Classical in
theorem tag87_forgery_lt (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {N : ℕ} (D : Fin 9 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin N))
    (A : ℕ) (hA : tag87ArrangementCount N G Tg ≤ A) (k e : ℕ)
    (hnum : arrNum A D ^ k * 2 ^ e < (secpQ ^ 10) ^ k) :
    (((univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin N, ∃ g : Fin 5 → Fin N, IsTag87Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 10) ^ k * 2 ^ e < 1 := by
  have hb : 0 < secpQ ^ 10 := pow_pos secpQ_pos _
  have e' : ((secpQ ^ 10 : ℕ) : ℚ) = (secpQ : ℚ) ^ 10 := by push_cast; rfl
  rw [← e']
  refine ratio_pow_lt_one hb (lt_of_le_of_lt ?_ hnum)
  have h1 := tag87_secp C hr hc D hD s y0 y1 G Tg
  have h2 : arrNum (tag87ArrangementCount N G Tg) D ≤ arrNum A D := by
    unfold arrNum arrMain
    gcongr
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h1.trans h2) k)

open scoped Classical in
/-- **86.994-bit level (`tags-87`):** any `μ = 1` disclosure of the 84-commitment pool at
`tags87D87Sorted = [57, 58, 59, 59, 59, 59, 59, 59, 59]` has per-trial forgery probability
`α < 2^(-86.994)`. -/
theorem tags87_forgery_87 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 84 → ZMod secpQ)
    (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 84))
    (hA : tag87ArrangementCount 84 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin 84, ∃ g : Fin 5 → Fin 84, IsTag87Arrangement 84 G Tg f g ∧
          ∀ i, RelaxedAccepts C (tags87D87Sorted i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86994 < 1 :=
  tag87_forgery_lt C hr hc tags87D87Sorted (by decide) s y0 y1 G Tg 1 hA 1000 86994
    tags87_target_87.1

open scoped Classical in
/-- **78.994-bit matched-key level (`tags-79-h256-turbo`):** any `μ = 1` disclosure of the
84-commitment pool at `tags79TurboDSorted = [58, 58, 59, 59, 59, 59, 59, 59, 59]` has per-trial
forgery probability `α < 2^(-78.994)`. -/
theorem tags79Turbo_forgery_79 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 84 → ZMod secpQ)
    (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 84))
    (hA : tag87ArrangementCount 84 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin 84, ∃ g : Fin 5 → Fin 84, IsTag87Arrangement 84 G Tg f g ∧
          ∀ i, RelaxedAccepts C (tags79TurboDSorted i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78994 < 1 :=
  tag87_forgery_lt C hr hc tags79TurboDSorted (by decide) s y0 y1 G Tg 1 hA 1000 78994
    tags79Turbo_target_79.1

open scoped Classical in
/-- Chained-digest forgery bound for `tags-87-h256` (`tags87H256DSorted = [58, 58, 58, 59×6]`,
`μ ≤ 1`): `α < 2^(-86.013)`. (On the shipped star topology, `TagH256Main` proves the tighter
`< 2^(-86.850)` matched-key and `< 2^(-86.843)` unconditional all-18-key bounds.) -/
theorem tags87H256_chained_forgery_86 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 84 → ZMod secpQ)
    (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 84))
    (hA : tag87ArrangementCount 84 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin 84, ∃ g : Fin 5 → Fin 84, IsTag87Arrangement 84 G Tg f g ∧
          ∀ i, RelaxedAccepts C (tags87H256DSorted i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86013 < 1 :=
  tag87_forgery_lt C hr hc tags87H256DSorted (by decide) s y0 y1 G Tg 1 hA 1000 86013
    tags87H256_chained_target_86.1

end Model


/-! ### Packing condition for `N = 84` and raw single-bank nonce counts -/

/-- The sufficient packing condition `4 N (L + 1) < q` holds for the `N = 84` pool at
`L = L_31` (`D = 59`), with `0.607` to `0.608` bits of room. -/
theorem multiPins84_packing_condition :
    4 * 84 * (Lmax 31 + 1) < secpQ ∧ 4 * 84 * (Lmax 31 + 1) = 4 * 84 * 2 ^ 247
    ∧ (4 * 84 * (Lmax 31 + 1)) ^ 1000 * 2 ^ 607 < secpQ ^ 1000
    ∧ secpQ ^ 1000 < (4 * 84 * (Lmax 31 + 1)) ^ 1000 * 2 ^ 608 := by
  decide +kernel

/-- Exact count of ordered 9-tuples of distinct entries from the 84-commitment pool:
`(84)_9 = 133,589,476,546,606,080 ≈ 2^56.891`. -/
def multiPins84Tuples : ℕ := Nat.descFactorial 84 9

theorem multiPins84_tuples_value :
    multiPins84Tuples = 133589476546606080
    ∧ 2 ^ 56890 < multiPins84Tuples ^ 1000
    ∧ multiPins84Tuples ^ 1000 < 2 ^ 56891 := by decide +kernel

/-- `(84)_9 ∏_i a_i`, times `q^9`, before the empirical schedule/arrangement filter `p_tot`. -/
def multiPins84RawThetaNum (D : Fin 9 → ℕ) : ℕ :=
  multiPins84Tuples * ∏ i, 4 * (Lmax (D i - 28) - Lmax (D i - 29))

set_option maxRecDepth 100000 in
/-- **Raw single-bank per-challenge probability bracket** for `tags-87` before empirical
schedule/`μ = 1` filters: `2^(-30.161) < p_raw < 2^(-30.160)` (`≈ 8.33421 × 10⁻¹⁰`). -/
theorem multiPins84_raw_nonce_counts :
    multiPins84RawThetaNum tags87D87 ^ 1000 * 2 ^ 30160 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < multiPins84RawThetaNum tags87D87 ^ 1000 * 2 ^ 30161 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Raw single-bank per-challenge probability bracket** for `tags-79-h256-turbo` before
empirical schedule/`μ = 1` filters: `2^(-22.161) < p_raw < 2^(-22.160)` (`≈ 2.13356 × 10⁻⁷`,
`256×` higher than `tags-87`). -/
theorem multiPins84_raw_nonce_counts_79Turbo :
    multiPins84RawThetaNum tags79TurboD ^ 1000 * 2 ^ 22160 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < multiPins84RawThetaNum tags79TurboD ^ 1000 * 2 ^ 22161 := by
  decide +kernel

/-- Exact identity of the raw single-bank nonce numerator between `tags-87-h256` (`3×58, 6×59`)
and `tags-87` (`1×57, 1×58, 7×59`), since `a_58 / a_59 = 2^(-8)` and `a_57 / a_59 = 2^(-16)`
yield `a_58^3 · a_59^6 = a_57 · a_58 · a_59^7` identically. -/
theorem multiPins84RawThetaNum_87H256_eq :
    multiPins84RawThetaNum tags87H256D = multiPins84RawThetaNum tags87D87 := by
  decide +kernel

/-- **Raw single-bank per-challenge probability bracket** for `tags-87-h256` (`3×58, 6×59`) before
empirical schedule/`μ = 1` filters: `2^(-30.161) < p_raw < 2^(-30.160)` (exact match to
`tags-87`). -/
theorem multiPins84_raw_nonce_counts_87H256 :
    multiPins84RawThetaNum tags87H256D ^ 1000 * 2 ^ 30160 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < multiPins84RawThetaNum tags87H256D ^ 1000 * 2 ^ 30161 := by
  rw [multiPins84RawThetaNum_87H256_eq]
  exact multiPins84_raw_nonce_counts


/-! ### Exact combinatorial valid-tuple count for `N = 84, H = 9, g = 5`

For the single-bank `tags-87` / `tags-87-h256` / `tags-79-h256-turbo` schedule
`[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]`, `tag87PoolRunDepth_of_tag87PoolRun` uniquely recovers
the opening 9-tuple `es` from the witness depths `(j1, j0, j4, j3, j2, j7, j6, j5, j8)`, which
factor into 6 independent depth constraints:
- `(j1 < 84, j0 < 83)` with `absDiff (j0 + 2) (j1 + 3) < 71`: `6,801`
- `(j4 < 82, j3 < 81)` with `2 ≤ absDiff (j3 + 5) (j4 + 6) < 81`: `6,399`
- `j2 < 69`: `69`
- `j7 < 72`: `72`
- `(j6 < 77, j5 < 76)` with `2 ≤ absDiff (j5 + 5) (j6 + 6) < 75`: `5,621`
- `j8 < 74`: `74`
Product: `89,931,487,571,191,728` (`67.3193%` of `(84)_9 = 133,589,476,546,606,080`). -/

section ExactValidCounts

/-- Exact combinatorial valid-tuple count for `N = 84, H = 9, g = 5`:
`6,801 × 6,399 × 69 × 72 × 5,621 × 74 = 89,931,487,571,191,728` (`67.3193%` of `(84)_9`). -/
def multiPins84ValidTuples : ℕ :=
  absDiffPairCountZero 84 83 2 3 71 *
  absDiffPairCountPos 82 81 5 6 2 81 *
  69 * 72 *
  absDiffPairCountPos 77 76 5 6 2 75 *
  74

/-- Kernel-checked exact values of each factor and `multiPins84ValidTuples ≤ multiPins84Tuples`. -/
theorem multiPins84ValidTuples_value :
    absDiffPairCountZero 84 83 2 3 71 = 6801
    ∧ absDiffPairCountPos 82 81 5 6 2 81 = 6399
    ∧ absDiffPairCountPos 77 76 5 6 2 75 = 5621
    ∧ multiPins84ValidTuples = 89931487571191728
    ∧ multiPins84ValidTuples ≤ multiPins84Tuples := by decide +kernel

/-- The set of opening 9-tuples `es : Fin 9 → Fin 84` accepted by `Tag87Accepts 84` for some
5-tag vector `ts`. -/
noncomputable def tag87ValidSet : Finset (Fin 9 → Fin 84) :=
  (Set.toFinite {es : Fin 9 → Fin 84 | ∃ ts : Fin 5 → Fin 84, Tag87Accepts 84 es ts}).toFinset

theorem mem_tag87ValidSet {es : Fin 9 → Fin 84} :
    es ∈ tag87ValidSet ↔ ∃ ts : Fin 5 → Fin 84, Tag87Accepts 84 es ts := by
  simp [tag87ValidSet]

set_option linter.constructorNameAsVariable false in
open scoped Classical in
/-- **Exact combinatorial bound on `tag87ValidSet`:** at most `89,931,487,571,191,728`
(`67.3193%` of `(84)_9`) ordered 9-tuples admit a valid `tags-87` / `tags-87-h256` /
`tags-79-h256-turbo` tag vector. -/
theorem card_tag87ValidSet_le : tag87ValidSet.card ≤ multiPins84ValidTuples := by
  let S01 : Finset (Fin 84 × Fin 83) :=
    univ.filter fun p => absDiff (p.2.val + 2) (p.1.val + 3) < 71
  let S34 : Finset (Fin 82 × Fin 81) :=
    univ.filter fun p => 2 ≤ absDiff (p.2.val + 5) (p.1.val + 6) ∧
      absDiff (p.2.val + 5) (p.1.val + 6) < 81
  let S2 : Finset (Fin 69) := univ
  let S7 : Finset (Fin 72) := univ
  let S56 : Finset (Fin 77 × Fin 76) :=
    univ.filter fun p => 2 ≤ absDiff (p.2.val + 5) (p.1.val + 6) ∧
      absDiff (p.2.val + 5) (p.1.val + 6) < 75
  let S8 : Finset (Fin 74) := univ
  have hS01 : S01.card = absDiffPairCountZero 84 83 2 3 71 :=
    card_absDiff_pairs_zero (by omega) (by omega)
  have hS34 : S34.card = absDiffPairCountPos 82 81 5 6 2 81 :=
    card_absDiff_pairs_pos (by omega) (by omega) (by omega)
  have hS2 : S2.card = 69 := by simp [S2]
  have hS7 : S7.card = 72 := by simp [S7]
  have hS56 : S56.card = absDiffPairCountPos 77 76 5 6 2 75 :=
    card_absDiff_pairs_pos (by omega) (by omega) (by omega)
  have hS8 : S8.card = 74 := by simp [S8]
  have hP0 : (S01 ×ˢ S34 ×ˢ S2 ×ˢ S7 ×ˢ S56 ×ˢ S8).card = multiPins84ValidTuples := by
    simp only [card_product, hS01, hS34, hS2, hS7, hS56, hS8, multiPins84ValidTuples, mul_assoc]
  obtain ⟨P, hP_card, hP_mem⟩ :
      ∃ P : Finset ((Fin 84 × Fin 83) × (Fin 82 × Fin 81) × Fin 69 × Fin 72 × (Fin 77 × Fin 76) × Fin 74),
        P.card = multiPins84ValidTuples ∧
        ∀ t, t ∈ P ↔
          absDiff (t.1.2.val + 2) (t.1.1.val + 3) < 71 ∧
          (2 ≤ absDiff (t.2.1.2.val + 5) (t.2.1.1.val + 6) ∧
            absDiff (t.2.1.2.val + 5) (t.2.1.1.val + 6) < 81) ∧
          (2 ≤ absDiff (t.2.2.2.2.1.2.val + 5) (t.2.2.2.2.1.1.val + 6) ∧
            absDiff (t.2.2.2.2.1.2.val + 5) (t.2.2.2.2.1.1.val + 6) < 75) :=
    ⟨S01 ×ˢ S34 ×ˢ S2 ×ˢ S7 ×ˢ S56 ×ˢ S8, hP0, fun t => by
      simp only [S01, S34, S2, S7, S56, S8, mem_product, mem_filter, mem_univ, true_and, and_true]⟩
  rw [← hP_card]
  have hwit : ∀ es ∈ tag87ValidSet,
      ∃ t ∈ P,
        ∃ ts rest, tag87PoolRunDepth (List.finRange 84)
          (tag87Numbers ![t.1.2.val, t.1.1.val, t.2.2.1.val, t.2.1.2.val, t.2.1.1.val,
            t.2.2.2.2.1.2.val, t.2.2.2.2.1.1.val, t.2.2.2.1.val, t.2.2.2.2.2.val])
          = some (es, ts, rest) := by
    intro es hes
    obtain ⟨ts, hacc⟩ := mem_tag87ValidSet.mp hes
    obtain ⟨w, rest, hrun⟩ := tag87Accepts_iff.mp hacc
    have hdepth := tag87PoolRunDepth_of_tag87PoolRun hrun
    obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j7, p7, j6, p8, j5, p9,
      rt1, p10, j8, p11, rt2, p12, rt3, p13, rt4,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, rfl, c0, c1, c2, c3, c4⟩ :=
      tag87PoolRun_eq_some_iff.mp hrun
    have l0 : (List.finRange 84).length = 84 := List.length_finRange
    have := takeEntry_lt h1; have := takeEntry_lt h2; have := takeEntry_lt h3
    have := takeEntry_lt h4; have := takeEntry_lt h5; have := takeEntry_lt h6
    have := takeEntry_lt h7; have := takeEntry_lt h8; have := takeEntry_lt h9
    have := takeEntry_lt h10; have := takeEntry_lt h11; have := takeEntry_lt h12
    have := takeEntry_lt h13; have := takeEntry_lt h14
    simp only [tag87Join0, tag87Join1, tag87Join2, tag87Join3, tag87Join4, tag87Numbers,
      tag87Above, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2 c3 c4
    rw [natAbs_sub_eq_absDiff] at c0 c2 c4
    refine ⟨((⟨j1, by omega⟩, ⟨j0, by omega⟩),
             (⟨j4, by omega⟩, ⟨j3, by omega⟩),
             ⟨j2, by omega⟩, ⟨j7, by omega⟩,
             (⟨j6, by omega⟩, ⟨j5, by omega⟩),
             ⟨j8, by omega⟩), ?_, ts, rest, hdepth⟩
    rw [hP_mem]
    dsimp only
    exact ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  let f : (Fin 9 → Fin 84) →
      (Fin 84 × Fin 83) × (Fin 82 × Fin 81) × Fin 69 × Fin 72 × (Fin 77 × Fin 76) × Fin 74 :=
    fun es => if h : es ∈ tag87ValidSet then (hwit es h).choose else
      ((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩),
       ⟨0, by omega⟩, ⟨0, by omega⟩, (⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro es hes
    have hes' : es ∈ tag87ValidSet := mem_coe.mp hes
    dsimp only [f]
    rw [dite_eq_left hes']
    exact mem_coe.mpr (hwit es hes').choose_spec.1
  · intro es1 h1 es2 h2 hfeq
    have h1' : es1 ∈ tag87ValidSet := mem_coe.mp h1
    have h2' : es2 ∈ tag87ValidSet := mem_coe.mp h2
    dsimp only [f] at hfeq
    rw [dite_eq_left h1', dite_eq_left h2'] at hfeq
    obtain ⟨ts1, rest1, hd1⟩ := (hwit es1 h1').choose_spec.2
    obtain ⟨ts2, rest2, hd2⟩ := (hwit es2 h2').choose_spec.2
    rw [hfeq] at hd1
    rw [hd1] at hd2
    exact (Prod.mk.inj (Option.some.inj hd2)).1

/-- Exact valid-tuple single-bank nonce numerator `multiPins84ValidTuples · ∏_i a_i` (times `q^9`),
tightening `multiPins84RawThetaNum` by the exact combinatorial factor `67.3193%`. -/
def multiPins84ValidThetaNum (D : Fin 9 → ℕ) : ℕ :=
  multiPins84ValidTuples * ∏ i, 4 * (Lmax (D i - 28) - Lmax (D i - 29))

theorem multiPins84ValidThetaNum_le_raw (D : Fin 9 → ℕ) :
    multiPins84ValidThetaNum D ≤ multiPins84RawThetaNum D := by
  unfold multiPins84ValidThetaNum multiPins84RawThetaNum
  exact Nat.mul_le_mul_right _ multiPins84ValidTuples_value.2.2.2.2

/-- Exact identity of the valid-tuple nonce numerator between `tags-87-h256` and `tags-87`. -/
theorem multiPins84ValidThetaNum_87H256_eq :
    multiPins84ValidThetaNum tags87H256D = multiPins84ValidThetaNum tags87D87 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Exact combinatorial valid-tuple per-challenge probability brackets** (`67.3193%` of raw):
- `tags-87` / `tags-87-h256`: `2^(-30.732) < p_valid < 2^(-30.731)` (`≈ 5.61053 × 10⁻¹⁰`)
- `tags-79-h256-turbo`: `2^(-22.732) < p_valid < 2^(-22.731)` (`≈ 1.43630 × 10⁻⁷`). -/
theorem multiPins84_valid_nonce_counts :
    (multiPins84ValidThetaNum tags87D87 ^ 1000 * 2 ^ 30731 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < multiPins84ValidThetaNum tags87D87 ^ 1000 * 2 ^ 30732)
    ∧ (multiPins84ValidThetaNum tags79TurboD ^ 1000 * 2 ^ 22731 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < multiPins84ValidThetaNum tags79TurboD ^ 1000 * 2 ^ 22732) := by
  decide +kernel

end ExactValidCounts

end PQSB
