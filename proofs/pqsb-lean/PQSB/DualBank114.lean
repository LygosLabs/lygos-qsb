/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Standard Lock v2 (`tags-80-v2` and `tags-88-v2`): dual-bank 114-commitment P2WSH lock with
deferred post-tag `g = 4` schedule `Opt2212f` (`[P2(0,1), F2+1(2,3,4->t0), P2(5,6), F1(7), t1..t3]`),
matching `src/tags_v2.rs`.

Each bank exposes `N = 114` active commitments: `N_SHARED = 73` shared commitments present in both
banks and `K_PRIVATE = 41` private commitments unique to that bank (`73 + 2 · 41 = 155` commitments
total in the witnessScript).

The `Opt2212f` schedule removes 12 commitments from the active pool in this order:
* Pair 0: position 1 (`w_1 = r_1 + 3`), position 0 (`w_0 = r_0 + 2`), `ta = |w_0 - w_1|`;
* Fused 2+1: position 4 (`w_4 = r_4 + 6`), position 3 (`w_3 = r_3 + 5`), position 2 (`w_2 = r_2 + 4`),
  tag 0 at depth `w_4 - 3`, `tb = |w_2 - w_3|`;
* Pair 2: position 6 (`w_6 = r_6 + 5`), position 5 (`w_5 = r_5 + 4`), `tc = |w_5 - w_6|`;
* Free: position 7 (`w_7 = r_7 + 3`);
* Deferred tags: tag 1 at depth `tc - 2`, tag 2 at depth `tb - 1`, tag 3 at depth `ta`.

Because every tag is removed after the positions that determine its depth, the four tags are
uniquely determined by the eight openings.

This file formalizes:
1. The `Opt2212f` pool check (`tagV2PoolRun`), deterministic evaluator (`tagV2Eval`, mirroring
   `eval_schedule`), and depth-driven script rule (`tagV2PoolRunDepth`, mirroring `entries_of`),
   together with their equivalence on duplicate-free pools, permutation/disjointness invariants,
   tag uniqueness, and the 1-byte `CScriptNum` bound `w_ℓ ≤ 119 < 128`.
2. Arrangements (`IsTagV2Arrangement`, `tagV2ArrangementCount`), equality of order count and pair
   count (`tagV2OrderCount_eq`), invariance under exposing tags of opened entries
   (`isTagV2Arrangement_iff_union`), closed form (`TagV2Closed`), and the kernel-verified
   arrangement search (`tagV2Search`, `tagV2ArrangementCount_eq_of_search`).
3. The dual-bank structure (`BankEntry`, `bankEmbed`, `sharedSet`, `privateSet`, `bankSet`),
   `hasPrivateOpening`, `hasPrivate`, `branchIsCanonical`, cross-bank non-replay
   (`dualBank_no_cross_replay`, `dualBank_no_cross_replay_hasPrivate`), and the exact dual-bank
   ordered 8-tuple count `2 · (114)_8 - (73)_8` (`dualBank_tuple_count`).
4. Cross-check vectors verified in the Lean kernel against `src/tags_v2.rs`.
5. Forgery bounds, secp256k1 80-bit (`tags-80-v2`) and 88-bit (`tags-88-v2`) targets, packing
   condition for `N = 114`, and raw dual-bank nonce counts for `TwoLevelParams.lean`.
-/
module

public import PQSB.MultiPins113

@[expose] public section

set_option exponentiation.threshold 600

-- Primality of the secp256k1 group order is a hypothesis of the model, as in `Params.lean`.
set_option linter.concreteInstances false

namespace PQSB

open Finset

/-! ### Constants and window profiles for `tags-80-v2` and `tags-88-v2` -/

/-- Active commitment pool size per bank (`N = 114`). -/
def dualBankN : ℕ := 114

/-- Private commitments per bank (`K = 41`). -/
def dualBankK : ℕ := 41

/-- Shared commitments present in both banks (`N - K = 73`). -/
def dualBankShared : ℕ := 73

/-- Window profile `d = [59, 59, 59, 59, 59, 57, 58, 59]` of `tags-80-v2` (`opt-v2-57-58-d5d6`). -/
def tagsV2D80 : Fin 8 → ℕ := ![59, 59, 59, 59, 59, 57, 58, 59]

/-- Sorted window profile `[57, 58, 59, 59, 59, 59, 59, 59]` of `tags-80-v2` (tightest gates
first for the `arrNum` peeling bound on the symmetric star topology `(D_i, D_8)`). -/
def tagsV2D80Sorted : Fin 8 → ℕ := ![57, 58, 59, 59, 59, 59, 59, 59]

/-- Window profile `d = [58, 59, 59, 59, 59, 57, 58, 59]` of `tags-88-v2`. -/
def tagsV2D88 : Fin 8 → ℕ := ![58, 59, 59, 59, 59, 57, 58, 59]

/-- Sorted window profile `[57, 58, 58, 59, 59, 59, 59, 59]` of `tags-88-v2` (tightest gates
first for the `arrNum` peeling bound on the symmetric star topology `(D_i, D_8)`). -/
def tagsV2D88Sorted : Fin 8 → ℕ := ![57, 58, 58, 59, 59, 59, 59, 59]


/-! ### The `Opt2212f` pool rule (`N = 114, H = 8, g = 4`) -/

section TagV2PoolRule

variable {α : Type*} [DecidableEq α]

/-- `u_ℓ`: stack items lying above the pool when gate `ℓ`'s variable `OP_ROLL` runs in `Opt2212f`:
`u = (2, 3, 4, 5, 6, 4, 5, 3)`. -/
def tagV2Above : Fin 8 → ℕ := ![2, 3, 4, 5, 6, 4, 5, 3]

/-- The pool depth `r_ℓ = w_ℓ - u_ℓ` reached by witness number `w_ℓ`. -/
def tagV2Depth (w : Fin 8 → ℕ) (ℓ : Fin 8) : ℤ := (w ℓ : ℤ) - tagV2Above ℓ

/-- Witness numbers `w_ℓ = r_ℓ + u_ℓ` from pool depths `r`. -/
def tagV2Numbers (r : Fin 8 → ℕ) : Fin 8 → ℕ := fun ℓ => r ℓ + tagV2Above ℓ

/-- Tag 0 pool depth: `w_4 - 3` (removed immediately after positions `1, 0, 4, 3, 2`). -/
def tagV2Join0 (w : Fin 8 → ℕ) : ℤ := (w 4 : ℤ) - 3

/-- Tag 1 pool depth: `|w_5 - w_6| - 2` (deferred after all 8 positions and tag 0). -/
def tagV2Join1 (w : Fin 8 → ℕ) : ℤ := (((w 5 : ℤ) - w 6).natAbs : ℤ) - 2

/-- Tag 2 pool depth: `|w_2 - w_3| - 1` (deferred after tag 1). -/
def tagV2Join2 (w : Fin 8 → ℕ) : ℤ := (((w 2 : ℤ) - w 3).natAbs : ℤ) - 1

/-- Tag 3 pool depth: `|w_0 - w_1|` (deferred after tag 2). -/
def tagV2Join3 (w : Fin 8 → ℕ) : ℤ := (((w 0 : ℤ) - w 1).natAbs : ℤ)

/-- **The `Opt2212f` pool rule as a check.** Given the pool, the eight opened entries `es` by gate
and the four tag entries `ts` by tag index, removes `es 1, es 0, es 4, es 3, es 2, ts 0, es 6,
es 5, es 7, ts 1, ts 2, ts 3` in that order, and accepts when every tag depth matches its join. -/
def tagV2PoolRun (pool : List α) (es : Fin 8 → α) (ts : Fin 4 → α) :
    Option ((Fin 8 → ℕ) × List α) :=
  (takeEntry pool (es 1)).bind fun r1 =>
  (takeEntry r1.2 (es 0)).bind fun r0 =>
  (takeEntry r0.2 (es 4)).bind fun r4 =>
  (takeEntry r4.2 (es 3)).bind fun r3 =>
  (takeEntry r3.2 (es 2)).bind fun r2 =>
  (takeEntry r2.2 (ts 0)).bind fun rt0 =>
  (takeEntry rt0.2 (es 6)).bind fun r6 =>
  (takeEntry r6.2 (es 5)).bind fun r5 =>
  (takeEntry r5.2 (es 7)).bind fun r7 =>
  (takeEntry r7.2 (ts 1)).bind fun rt1 =>
  (takeEntry rt1.2 (ts 2)).bind fun rt2 =>
  (takeEntry rt2.2 (ts 3)).bind fun rt3 =>
  let w := tagV2Numbers ![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1]
  if (rt0.1 : ℤ) = tagV2Join0 w ∧ (rt1.1 : ℤ) = tagV2Join1 w ∧
      (rt2.1 : ℤ) = tagV2Join2 w ∧ (rt3.1 : ℤ) = tagV2Join3 w then
    some (w, rt3.2)
  else none

/-- **Deterministic post-tag evaluator** (mirroring `eval_schedule` of `tags_v2.rs`). Given the
pool and the eight opened entries `es`, removes the openings and directly pulls the four tags at
their computed join depths. -/
def tagV2Eval (pool : List α) (es : Fin 8 → α) :
    Option ((Fin 4 → α) × (Fin 8 → ℕ) × List α) :=
  (takeEntry pool (es 1)).bind fun r1 =>
  (takeEntry r1.2 (es 0)).bind fun r0 =>
  (takeEntry r0.2 (es 4)).bind fun r4 =>
  (takeEntry r4.2 (es 3)).bind fun r3 =>
  (takeEntry r3.2 (es 2)).bind fun r2 =>
  let w0 := r0.1 + 2; let w1 := r1.1 + 3
  let w2 := r2.1 + 4; let w3 := r3.1 + 5; let w4 := r4.1 + 6
  (takeAtIdx r2.2 ((w4 : ℤ) - 3)).bind fun rt0 =>
  (takeEntry rt0.2 (es 6)).bind fun r6 =>
  (takeEntry r6.2 (es 5)).bind fun r5 =>
  (takeEntry r5.2 (es 7)).bind fun r7 =>
  let w5 := r5.1 + 4; let w6 := r6.1 + 5; let w7 := r7.1 + 3
  (takeAtIdx r7.2 ((((w5 : ℤ) - w6).natAbs : ℤ) - 2)).bind fun rt1 =>
  (takeAtIdx rt1.2 ((((w2 : ℤ) - w3).natAbs : ℤ) - 1)).bind fun rt2 =>
  (takeAtIdx rt2.2 ((((w0 : ℤ) - w1).natAbs : ℤ))).map fun rt3 =>
  (![rt0.1, rt1.1, rt2.1, rt3.1], ![w0, w1, w2, w3, w4, w5, w6, w7], rt3.2)

/-- **The depth-driven pool rule of Bitcoin Script** (mirroring `entries_of` of `tags_v2.rs`).
Given witness numbers `w`, runs the 12 `OP_ROLL`s in the script's order and returns the eight
entries, four tags, and surviving pool. -/
def tagV2PoolRunDepth (pool : List α) (w : Fin 8 → ℕ) :
    Option ((Fin 8 → α) × (Fin 4 → α) × List α) :=
  (takeAtIdx pool (tagV2Depth w 1)).bind fun r1 =>
  (takeAtIdx r1.2 (tagV2Depth w 0)).bind fun r0 =>
  (takeAtIdx r0.2 (tagV2Depth w 4)).bind fun r4 =>
  (takeAtIdx r4.2 (tagV2Depth w 3)).bind fun r3 =>
  (takeAtIdx r3.2 (tagV2Depth w 2)).bind fun r2 =>
  (takeAtIdx r2.2 (tagV2Join0 w)).bind fun rt0 =>
  (takeAtIdx rt0.2 (tagV2Depth w 6)).bind fun r6 =>
  (takeAtIdx r6.2 (tagV2Depth w 5)).bind fun r5 =>
  (takeAtIdx r5.2 (tagV2Depth w 7)).bind fun r7 =>
  (takeAtIdx r7.2 (tagV2Join1 w)).bind fun rt1 =>
  (takeAtIdx rt1.2 (tagV2Join2 w)).bind fun rt2 =>
  (takeAtIdx rt2.2 (tagV2Join3 w)).map fun rt3 =>
  (![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1], ![rt0.1, rt1.1, rt2.1, rt3.1], rt3.2)

/-- Unfolded form of an accepted `tagV2PoolRun`. -/
theorem tagV2PoolRun_eq_some_iff {pool : List α} {es : Fin 8 → α} {ts : Fin 4 → α}
    {w : Fin 8 → ℕ} {rest : List α} :
    tagV2PoolRun pool es ts = some (w, rest) ↔
      ∃ j1 p1 j0 p2 j4 p3 j3 p4 j2 p5 rt0 p6 j6 p7 j5 p8 j7 p9 rt1 p10 rt2 p11 rt3,
        takeEntry pool (es 1) = some (j1, p1) ∧
        takeEntry p1 (es 0) = some (j0, p2) ∧
        takeEntry p2 (es 4) = some (j4, p3) ∧
        takeEntry p3 (es 3) = some (j3, p4) ∧
        takeEntry p4 (es 2) = some (j2, p5) ∧
        takeEntry p5 (ts 0) = some (rt0, p6) ∧
        takeEntry p6 (es 6) = some (j6, p7) ∧
        takeEntry p7 (es 5) = some (j5, p8) ∧
        takeEntry p8 (es 7) = some (j7, p9) ∧
        takeEntry p9 (ts 1) = some (rt1, p10) ∧
        takeEntry p10 (ts 2) = some (rt2, p11) ∧
        takeEntry p11 (ts 3) = some (rt3, rest) ∧
        w = tagV2Numbers ![j0, j1, j2, j3, j4, j5, j6, j7] ∧
        (rt0 : ℤ) = tagV2Join0 w ∧ (rt1 : ℤ) = tagV2Join1 w ∧
        (rt2 : ℤ) = tagV2Join2 w ∧ (rt3 : ℤ) = tagV2Join3 w := by
  constructor
  · intro h
    unfold tagV2PoolRun at h
    obtain ⟨⟨j1, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j0, p2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j4, p3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j3, p4⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j2, p5⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt0, p6⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j6, p7⟩, h7, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j5, p8⟩, h8, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j7, p9⟩, h9, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt1, p10⟩, h10, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt2, p11⟩, h11, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt3, r⟩, h12, hc⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at hc
    split_ifs at hc with hck
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
    exact ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j6, p7, j5, p8, j7, p9,
      rt1, p10, rt2, p11, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, hck⟩
  · rintro ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j6, p7, j5, p8, j7, p9,
      rt1, p10, rt2, p11, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, hck⟩
    unfold tagV2PoolRun
    rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
      h5, Option.bind_some, h6, Option.bind_some, h7, Option.bind_some, h8, Option.bind_some,
      h9, Option.bind_some, h10, Option.bind_some, h11, Option.bind_some, h12, Option.bind_some]
    simp only [hck, and_self, ↓reduceIte]

/-- **Permutation invariant.** The eight opened entries, four tag entries, and surviving pool form
a permutation of the initial pool, so no commitment is ever used twice. -/
theorem tagV2PoolRun_perm {pool : List α} {es : Fin 8 → α} {ts : Fin 4 → α}
    {w : Fin 8 → ℕ} {rest : List α} (h : tagV2PoolRun pool es ts = some (w, rest)) :
    (List.ofFn es ++ List.ofFn ts ++ rest).Perm pool := by
  obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j6, p7, j5, p8, j7, p9,
    rt1, p10, rt2, p11, rt3,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := tagV2PoolRun_eq_some_iff.mp h
  have hcomb : (es 1 :: es 0 :: es 4 :: es 3 :: es 2 :: ts 0 :: es 6 :: es 5 :: es 7 ::
      ts 1 :: ts 2 :: ts 3 :: rest).Perm pool := by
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
    exact takeEntry_perm h12
  have hof : List.ofFn es ++ List.ofFn ts ++ rest
      = [es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, ts 0, ts 1, ts 2, ts 3] ++ rest := by
    simp [List.ofFn_succ]
  rw [hof]
  have hreord : ([es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7, ts 0, ts 1, ts 2, ts 3]).Perm
      [es 1, es 0, es 4, es 3, es 2, ts 0, es 6, es 5, es 7, ts 1, ts 2, ts 3] := by
    -- swap es 0 / es 1
    refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
    -- reorder [es 2, es 3, es 4, es 5, es 6, es 7, ts 0, ...] to [es 4, es 3, es 2, ts 0, es 6, es 5, es 7, ...]
    have h234 : [es 2, es 3, es 4].Perm [es 4, es 3, es 2] :=
      (List.reverse_perm [es 2, es 3, es 4]).symm
    have h567t : [es 5, es 6, es 7, ts 0].Perm [ts 0, es 6, es 5, es 7] := by
      refine (List.perm_middle (l₁ := [es 5, es 6, es 7]) (l₂ := [])).trans ?_
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
    have hmid : ([es 2, es 3, es 4] ++ [es 5, es 6, es 7, ts 0] ++ [ts 1, ts 2, ts 3]).Perm
        ([es 4, es 3, es 2] ++ [ts 0, es 6, es 5, es 7] ++ [ts 1, ts 2, ts 3]) :=
      (h234.append h567t).append_right _
    simpa using hmid
  exact (hreord.append_right rest).trans hcomb

/-- An accepted run removes 12 commitments: `pool.length - 12` remain (102 for `N = 114`). -/
theorem tagV2PoolRun_length {pool : List α} {es : Fin 8 → α} {ts : Fin 4 → α}
    {w : Fin 8 → ℕ} {rest : List α} (h : tagV2PoolRun pool es ts = some (w, rest)) :
    rest.length = pool.length - 12 := by
  have hlen := (tagV2PoolRun_perm h).length_eq
  simp only [List.length_append, List.length_ofFn] at hlen
  omega

/-- **Depth-driven rule implies the check (forward).** On a duplicate-free pool, running the 12
script `OP_ROLL`s from witness numbers `w` produces entries and tags accepted by `tagV2PoolRun`
with the same numbers `w` and surviving pool. -/
theorem tagV2PoolRun_of_depth {pool : List α} (hnd : pool.Nodup) {w : Fin 8 → ℕ}
    {es : Fin 8 → α} {ts : Fin 4 → α} {rest : List α}
    (h : tagV2PoolRunDepth pool w = some (es, ts, rest)) :
    tagV2PoolRun pool es ts = some (w, rest) := by
  unfold tagV2PoolRunDepth at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨e1, p1⟩, h1, ⟨e0, p2⟩, h0, ⟨e4, p3⟩, h4, ⟨e3, p4⟩, h3, ⟨e2, p5⟩, h2,
    ⟨t0, p6⟩, ht0, ⟨e6, p7⟩, h6, ⟨e5, p8⟩, h5, ⟨e7, p9⟩, h7,
    ⟨t1, p10⟩, ht1, ⟨t2, p11⟩, ht2, ⟨t3, r⟩, ht3, rfl, rfl, rfl⟩ := h
  obtain ⟨n1, k1, d1⟩ := takeEntry_of_takeAtIdx hnd h1
  obtain ⟨n0, k0, d0⟩ := takeEntry_of_takeAtIdx d1 h0
  obtain ⟨n4, k4, d4⟩ := takeEntry_of_takeAtIdx d0 h4
  obtain ⟨n3, k3, d3⟩ := takeEntry_of_takeAtIdx d4 h3
  obtain ⟨n2, k2, d2⟩ := takeEntry_of_takeAtIdx d3 h2
  obtain ⟨nt0, kt0, dt0⟩ := takeEntry_of_takeAtIdx d2 ht0
  obtain ⟨n6, k6, d6⟩ := takeEntry_of_takeAtIdx dt0 h6
  obtain ⟨n5, k5, d5⟩ := takeEntry_of_takeAtIdx d6 h5
  obtain ⟨n7, k7, d7⟩ := takeEntry_of_takeAtIdx d5 h7
  obtain ⟨nt1, kt1, dt1⟩ := takeEntry_of_takeAtIdx d7 ht1
  obtain ⟨nt2, kt2, dt2⟩ := takeEntry_of_takeAtIdx dt1 ht2
  obtain ⟨nt3, kt3, -⟩ := takeEntry_of_takeAtIdx dt2 ht3
  have hw : tagV2Numbers ![(tagV2Depth w 0).toNat, (tagV2Depth w 1).toNat, (tagV2Depth w 2).toNat,
      (tagV2Depth w 3).toNat, (tagV2Depth w 4).toNat, (tagV2Depth w 5).toNat,
      (tagV2Depth w 6).toNat, (tagV2Depth w 7).toNat] = w := by
    funext ℓ
    fin_cases ℓ <;>
      simp [tagV2Numbers, tagV2Depth, tagV2Above] at * <;> omega
  refine tagV2PoolRun_eq_some_iff.mpr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _,
    k1, k0, k4, k3, k2, kt0, k6, k5, k7, kt1, kt2, kt3, hw.symm, ?_, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg nt0]
  · rw [Int.toNat_of_nonneg nt1]
  · rw [Int.toNat_of_nonneg nt2]
  · rw [Int.toNat_of_nonneg nt3]

/-- **The check implies the depth-driven rule (converse).** Any entries and tags accepted by
`tagV2PoolRun` are recovered by `tagV2PoolRunDepth` from the returned witness numbers `w`. -/
theorem tagV2PoolRunDepth_of_tagV2PoolRun {pool : List α} {es : Fin 8 → α} {ts : Fin 4 → α}
    {w : Fin 8 → ℕ} {rest : List α} (h : tagV2PoolRun pool es ts = some (w, rest)) :
    tagV2PoolRunDepth pool w = some (es, ts, rest) := by
  obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j6, p7, j5, p8, j7, p9,
    rt1, p10, rt2, p11, rt3,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, c0, c1, c2, c3⟩ :=
    tagV2PoolRun_eq_some_iff.mp h
  have hd : ∀ ℓ : Fin 8, tagV2Depth (tagV2Numbers ![j0, j1, j2, j3, j4, j5, j6, j7]) ℓ
      = ((![j0, j1, j2, j3, j4, j5, j6, j7] ℓ : ℕ) : ℤ) := by
    intro ℓ; simp [tagV2Depth, tagV2Numbers]
  have hes : ![es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7] = es := by
    funext i; fin_cases i <;> rfl
  have hts : ![ts 0, ts 1, ts 2, ts 3] = ts := by
    funext i; fin_cases i <;> rfl
  unfold tagV2PoolRunDepth
  rw [hd 1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [takeAtIdx_of_takeEntry h1, Option.bind_some, hd 0]; simp only [Matrix.cons_val_zero]
  rw [takeAtIdx_of_takeEntry h2, Option.bind_some, hd 4]; simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h3, Option.bind_some, hd 3]; simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h4, Option.bind_some, hd 2]; simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h5, Option.bind_some, ← c0,
    takeAtIdx_of_takeEntry h6, Option.bind_some, hd 6]; simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h7, Option.bind_some, hd 5]; simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h8, Option.bind_some, hd 7]; simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h9, Option.bind_some, ← c1,
    takeAtIdx_of_takeEntry h10, Option.bind_some, ← c2,
    takeAtIdx_of_takeEntry h11, Option.bind_some, ← c3,
    takeAtIdx_of_takeEntry h12, Option.map_some, hes, hts]

/-- **Equivalence with deterministic `tagV2Eval` (forward).** -/
theorem tagV2PoolRun_of_eval {pool : List α} (hnd : pool.Nodup) {es : Fin 8 → α}
    {ts : Fin 4 → α} {w : Fin 8 → ℕ} {rest : List α}
    (h : tagV2Eval pool es = some (ts, w, rest)) :
    tagV2PoolRun pool es ts = some (w, rest) := by
  unfold tagV2Eval at h
  obtain ⟨⟨j1, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨j0, p2⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨j4, p3⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨j3, p4⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨j2, p5⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  obtain ⟨⟨t0, p6⟩, ht0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨j6, p7⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨j5, p8⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨j7, p9⟩, h7, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  obtain ⟨⟨t1, p10⟩, ht1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨t2, p11⟩, ht2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨t3, r⟩, ht3, heq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
  have d1 := nodup_of_takeEntry hnd h1
  have d0 := nodup_of_takeEntry d1 h0
  have d4 := nodup_of_takeEntry d0 h4
  have d3 := nodup_of_takeEntry d4 h3
  have d2 := nodup_of_takeEntry d3 h2
  obtain ⟨nt0, kt0, dt0⟩ := takeEntry_of_takeAtIdx d2 ht0
  have d6 := nodup_of_takeEntry dt0 h6
  have d5 := nodup_of_takeEntry d6 h5
  have d7 := nodup_of_takeEntry d5 h7
  obtain ⟨nt1, kt1, dt1⟩ := takeEntry_of_takeAtIdx d7 ht1
  obtain ⟨nt2, kt2, dt2⟩ := takeEntry_of_takeAtIdx dt1 ht2
  obtain ⟨nt3, kt3, -⟩ := takeEntry_of_takeAtIdx dt2 ht3
  have hw : tagV2Numbers ![j0, j1, j2, j3, j4, j5, j6, j7] =
      ![j0 + 2, j1 + 3, j2 + 4, j3 + 5, j4 + 6, j5 + 4, j6 + 5, j7 + 3] := by
    funext ℓ; fin_cases ℓ <;> rfl
  refine tagV2PoolRun_eq_some_iff.mpr ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, _, p6,
    j6, p7, j5, p8, j7, p9, _, p10, _, p11, _,
    h1, h0, h4, h3, h2, kt0, h6, h5, h7, kt1, kt2, kt3, hw.symm, ?_, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg nt0]; rfl
  · rw [Int.toNat_of_nonneg nt1]; rfl
  · rw [Int.toNat_of_nonneg nt2]; rfl
  · rw [Int.toNat_of_nonneg nt3]; rfl

/-- **Equivalence with deterministic `tagV2Eval` (converse).** -/
theorem tagV2Eval_of_tagV2PoolRun {pool : List α} {es : Fin 8 → α} {ts : Fin 4 → α}
    {w : Fin 8 → ℕ} {rest : List α} (h : tagV2PoolRun pool es ts = some (w, rest)) :
    tagV2Eval pool es = some (ts, w, rest) := by
  obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j6, p7, j5, p8, j7, p9,
    rt1, p10, rt2, p11, rt3,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, c0, c1, c2, c3⟩ :=
    tagV2PoolRun_eq_some_iff.mp h
  have hts : ![ts 0, ts 1, ts 2, ts 3] = ts := by
    funext i; fin_cases i <;> rfl
  have hw : ![j0 + 2, j1 + 3, j2 + 4, j3 + 5, j4 + 6, j5 + 4, j6 + 5, j7 + 3] =
      tagV2Numbers ![j0, j1, j2, j3, j4, j5, j6, j7] := by
    funext ℓ; fin_cases ℓ <;> rfl
  simp only [tagV2Join0, tagV2Join1, tagV2Join2, tagV2Join3, tagV2Numbers, tagV2Above,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2 c3
  unfold tagV2Eval
  rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
    h5, Option.bind_some]
  dsimp only
  rw [← c0, takeAtIdx_of_takeEntry h6, Option.bind_some,
    h7, Option.bind_some, h8, Option.bind_some, h9, Option.bind_some]
  dsimp only
  rw [← c1, takeAtIdx_of_takeEntry h10, Option.bind_some,
    ← c2, takeAtIdx_of_takeEntry h11, Option.bind_some,
    ← c3, takeAtIdx_of_takeEntry h12, Option.map_some, hts, hw]

/-- **Post-tag determinism.** For fixed openings `es`, the four tags `ts`, witness numbers `w`,
and surviving pool `rest` are uniquely determined. -/
theorem tagV2PoolRun_tags_unique {pool : List α} {es : Fin 8 → α} {ts ts' : Fin 4 → α}
    {w w' : Fin 8 → ℕ} {rest rest' : List α}
    (h1 : tagV2PoolRun pool es ts = some (w, rest))
    (h2 : tagV2PoolRun pool es ts' = some (w', rest')) :
    ts = ts' ∧ w = w' ∧ rest = rest' := by
  have e1 := tagV2Eval_of_tagV2PoolRun h1
  have e2 := tagV2Eval_of_tagV2PoolRun h2
  rw [e1] at e2
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
  exact ⟨rfl, rfl, rfl⟩

/-- **1-byte `CScriptNum` bound for `Opt2212f`.** On a pool of `n` commitments, every witness
number satisfies `w ℓ ≤ n + 3` (`w_4 ≤ n + 3`, `w_1 ≤ n + 2`, etc.). For `n = 114`, every witness
number is at most `117 < 128`, so it always fits in a single-byte Bitcoin Script number. -/
theorem tagV2PoolRun_numbers_le {pool : List α} {es : Fin 8 → α} {ts : Fin 4 → α}
    {w : Fin 8 → ℕ} {rest : List α} (h : tagV2PoolRun pool es ts = some (w, rest)) (ℓ : Fin 8) :
    w ℓ ≤ pool.length + 3 := by
  obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j6, p7, j5, p8, j7, p9,
    rt1, p10, rt2, p11, rt3,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, -⟩ := tagV2PoolRun_eq_some_iff.mp h
  have := takeEntry_lt h1; have := takeEntry_lt h2; have := takeEntry_lt h3
  have := takeEntry_lt h4; have := takeEntry_lt h5; have := takeEntry_lt h6
  have := takeEntry_lt h7; have := takeEntry_lt h8; have := takeEntry_lt h9
  fin_cases ℓ <;> simp [tagV2Numbers, tagV2Above] <;> omega

end TagV2PoolRule


/-! ### Disclosure properties and arrangements -/

section TagV2Disclosure

variable {N : ℕ} {es : Fin 8 → Fin N} {ts : Fin 4 → Fin N}

/-- The `Opt2212f` check accepts openings `es` and tags `ts` on the full pool `0, …, N - 1`. -/
def TagV2Accepts (N : ℕ) (es : Fin 8 → Fin N) (ts : Fin 4 → Fin N) : Prop :=
  (tagV2PoolRun (List.finRange N) es ts).isSome

instance (N : ℕ) (es : Fin 8 → Fin N) (ts : Fin 4 → Fin N) : Decidable (TagV2Accepts N es ts) := by
  unfold TagV2Accepts; infer_instance

theorem tagV2Accepts_iff :
    TagV2Accepts N es ts ↔ ∃ w rest, tagV2PoolRun (List.finRange N) es ts = some (w, rest) := by
  unfold TagV2Accepts
  constructor
  · intro h
    obtain ⟨⟨w, rest⟩, hw⟩ := Option.isSome_iff_exists.mp h
    exact ⟨w, rest, hw⟩
  · rintro ⟨w, rest, h⟩
    rw [h]; rfl

theorem tagV2Accepts_tags_unique {ts' : Fin 4 → Fin N}
    (h1 : TagV2Accepts N es ts) (h2 : TagV2Accepts N es ts') : ts = ts' := by
  obtain ⟨w, rest, hr1⟩ := tagV2Accepts_iff.mp h1
  obtain ⟨w', rest', hr2⟩ := tagV2Accepts_iff.mp h2
  exact (tagV2PoolRun_tags_unique hr1 hr2).1

theorem nodup_of_tagV2Accepts (h : TagV2Accepts N es ts) :
    (List.ofFn es ++ List.ofFn ts).Nodup := by
  obtain ⟨w, rest, hrun⟩ := tagV2Accepts_iff.mp h
  have hnd := (tagV2PoolRun_perm hrun).nodup_iff.mpr (List.nodup_finRange N)
  exact (List.nodup_append.mp hnd).1

/-- Every accepted run opens 8 pairwise distinct entries. -/
theorem injective_of_tagV2Accepts (h : TagV2Accepts N es ts) : Function.Injective es :=
  List.nodup_ofFn.mp (List.nodup_append.mp (nodup_of_tagV2Accepts h)).1

/-- Every accepted run consumes 4 pairwise distinct tag entries. -/
theorem injective_tags_of_tagV2Accepts (h : TagV2Accepts N es ts) : Function.Injective ts :=
  List.nodup_ofFn.mp (List.nodup_append.mp (nodup_of_tagV2Accepts h)).2.1

/-- No tag entry coincides with any opened gate entry. -/
theorem disjoint_of_tagV2Accepts (h : TagV2Accepts N es ts) :
    Disjoint (univ.image es) (univ.image ts) := by
  have hnd := List.nodup_append.mp (nodup_of_tagV2Accepts h)
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  obtain ⟨k, -, hk⟩ := mem_image.mp hb
  exact hnd.2.2 (es i) (List.mem_ofFn.mpr ⟨i, rfl⟩) (es i) (List.mem_ofFn.mpr ⟨k, hk⟩) rfl

/-- The 8 opened entries have cardinality 8. -/
theorem card_gates_of_tagV2Accepts (h : TagV2Accepts N es ts) : (univ.image es).card = 8 := by
  rw [card_image_of_injective _ (injective_of_tagV2Accepts h), card_univ, Fintype.card_fin]

/-- The 4 tag entries have cardinality 4. -/
theorem card_tags_of_tagV2Accepts (h : TagV2Accepts N es ts) : (univ.image ts).card = 4 := by
  rw [card_image_of_injective _ (injective_tags_of_tagV2Accepts h), card_univ, Fintype.card_fin]

/-- A valid run removes 12 distinct commitments from the pool (`8` openings + `4` tags). -/
theorem card_used_of_tagV2Accepts (h : TagV2Accepts N es ts) :
    (univ.image es ∪ univ.image ts).card = 12 := by
  rw [card_union_of_disjoint (disjoint_of_tagV2Accepts h), card_gates_of_tagV2Accepts h,
    card_tags_of_tagV2Accepts h]

/-- A valid run leaves `N - 12` commitments in the pool (`102` for `N = 114`). -/
theorem rest_length_of_tagV2Accepts {w : Fin 8 → ℕ} {rest : List (Fin N)}
    (h : tagV2PoolRun (List.finRange N) es ts = some (w, rest)) : rest.length = N - 12 := by
  rw [tagV2PoolRun_length h, List.length_finRange]

/-- On the 114-commitment pool every witness number is strictly below 128 (1-byte `CScriptNum`). -/
theorem tagV2_114_numbers_lt {es : Fin 8 → Fin 114} {ts : Fin 4 → Fin 114} {w : Fin 8 → ℕ}
    {rest : List (Fin 114)} (h : tagV2PoolRun (List.finRange 114) es ts = some (w, rest))
    (ℓ : Fin 8) : w ℓ < 128 := by
  have := tagV2PoolRun_numbers_le h ℓ
  rw [List.length_finRange] at this
  omega

/-- **An arrangement of a disclosure `(G, Tg)`**: an injective order `f` of the eight disclosed
openings and an injective aim `g` of the four disclosed tags that the `Opt2212f` check accepts.
When `Tg.card = 4`, this matches `arrangements_cap2` of `tags_v2.rs` (uncapped). -/
def IsTagV2Arrangement (N : ℕ) (G Tg : Finset (Fin N)) (f : Fin 8 → Fin N) (g : Fin 4 → Fin N) :
    Prop :=
  Function.Injective f ∧ univ.image f = G ∧ Function.Injective g ∧ (∀ k, g k ∈ Tg) ∧
    TagV2Accepts N f g

instance (N : ℕ) (G Tg : Finset (Fin N)) (f : Fin 8 → Fin N) (g : Fin 4 → Fin N) :
    Decidable (IsTagV2Arrangement N G Tg f g) := by
  unfold IsTagV2Arrangement; infer_instance

/-- The number of accepted arrangements `(f, g)` of a disclosure `(G, Tg)`. -/
def tagV2ArrangementCount (N : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun p : (Fin 8 → Fin N) × (Fin 4 → Fin N) =>
    IsTagV2Arrangement N G Tg p.1 p.2).card

/-- The number of orders `f` of the openings for which some aim `g` of the tags is accepted. -/
def tagV2OrderCount (N : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun f : Fin 8 → Fin N => ∃ g, IsTagV2Arrangement N G Tg f g).card

/-- **Exact equality between orders and pairs.** Because `Opt2212f` uses post-tags only, each
accepting order `f` determines its tag vector `g` uniquely, so `tagV2OrderCount = tagV2ArrangementCount`. -/
theorem tagV2OrderCount_eq (G Tg : Finset (Fin N)) :
    tagV2OrderCount N G Tg = tagV2ArrangementCount N G Tg := by
  unfold tagV2OrderCount tagV2ArrangementCount
  have himg : (univ.filter fun f : Fin 8 → Fin N => ∃ g, IsTagV2Arrangement N G Tg f g)
      = (univ.filter fun p : (Fin 8 → Fin N) × (Fin 4 → Fin N) =>
          IsTagV2Arrangement N G Tg p.1 p.2).image Prod.fst := by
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
    exact Prod.ext rfl (tagV2Accepts_tags_unique ha1 ha2))

/-- The released pair is an arrangement of its own disclosure. -/
theorem isTagV2Arrangement_self (h : TagV2Accepts N es ts) :
    IsTagV2Arrangement N (univ.image es) (univ.image ts) es ts :=
  ⟨injective_of_tagV2Accepts h, rfl, injective_tags_of_tagV2Accepts h,
    fun k => mem_image_of_mem ts (mem_univ k), h⟩

/-- Every valid signature leaves at least one arrangement. -/
theorem one_le_tagV2ArrangementCount (h : TagV2Accepts N es ts) :
    1 ≤ tagV2ArrangementCount N (univ.image es) (univ.image ts) :=
  card_pos.mpr ⟨(es, ts), mem_filter.mpr ⟨mem_univ _, isTagV2Arrangement_self h⟩⟩

/-- **Hashing opened scalars forward creates no extra arrangements.** A forger can compute the
tag `SHA256` of every opened entry in `G`, but all eight openings are consumed by the eight gate
positions and tags are disjoint from openings, so allowing tags from `G ∪ Tg` admits the exact
same arrangements. -/
theorem isTagV2Arrangement_iff_union {G Tg : Finset (Fin N)} (f : Fin 8 → Fin N)
    (g : Fin 4 → Fin N) :
    IsTagV2Arrangement N G Tg f g ↔
      Function.Injective f ∧ univ.image f = G ∧ Function.Injective g ∧ (∀ k, g k ∈ G ∪ Tg) ∧
        TagV2Accepts N f g := by
  constructor
  · rintro ⟨hf, himg, hg, hT, hacc⟩
    exact ⟨hf, himg, hg, fun k => mem_union_right _ (hT k), hacc⟩
  · rintro ⟨hf, himg, hg, hT, hacc⟩
    refine ⟨hf, himg, hg, fun k => ?_, hacc⟩
    rcases mem_union.mp (hT k) with hG | hk
    · exact absurd (mem_image_of_mem g (mem_univ k))
        (disjoint_left.mp (disjoint_of_tagV2Accepts hacc) (himg ▸ hG))
    · exact hk

end TagV2Disclosure


/-! ### Closed form and kernel-verified arrangement search -/

section TagV2ClosedAndSearch

/-- **An accepted `Opt2212f` run in closed form** on the values `a : Fin 8 → ℕ` of the openings
and `b : Fin 4 → ℕ` of the tags: each commitment is absent from the prefix already removed, and
the four post-tag joins hold with pool depths written via `nIdx`. -/
def TagV2Closed (a : Fin 8 → ℕ) (b : Fin 4 → ℕ) : Prop :=
  a 0 ∉ [a 1] ∧
  a 4 ∉ [a 0, a 1] ∧
  a 3 ∉ [a 4, a 0, a 1] ∧
  a 2 ∉ [a 3, a 4, a 0, a 1] ∧
  b 0 ∉ [a 2, a 3, a 4, a 0, a 1] ∧
  a 6 ∉ [b 0, a 2, a 3, a 4, a 0, a 1] ∧
  a 5 ∉ [a 6, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  a 7 ∉ [a 5, a 6, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  b 1 ∉ [a 7, a 5, a 6, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  b 2 ∉ [b 1, a 7, a 5, a 6, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  b 3 ∉ [b 2, b 1, a 7, a 5, a 6, b 0, a 2, a 3, a 4, a 0, a 1] ∧
  -- tag 0: `rt0 = w_4 - 3 = r_4 + 3`
  nIdx [a 2, a 3, a 4, a 0, a 1] (b 0) = nIdx [a 0, a 1] (a 4) + 3 ∧
  -- tag 1: `rt1 + 2 = |w_5 - w_6|`
  nIdx [a 7, a 5, a 6, b 0, a 2, a 3, a 4, a 0, a 1] (b 1) + 2
    = absDiff (nIdx [a 6, b 0, a 2, a 3, a 4, a 0, a 1] (a 5) + 4)
        (nIdx [b 0, a 2, a 3, a 4, a 0, a 1] (a 6) + 5) ∧
  -- tag 2: `rt2 + 1 = |w_2 - w_3|`
  nIdx [b 1, a 7, a 5, a 6, b 0, a 2, a 3, a 4, a 0, a 1] (b 2) + 1
    = absDiff (nIdx [a 3, a 4, a 0, a 1] (a 2) + 4)
        (nIdx [a 4, a 0, a 1] (a 3) + 5) ∧
  -- tag 3: `rt3 = |w_0 - w_1|`
  nIdx [b 2, b 1, a 7, a 5, a 6, b 0, a 2, a 3, a 4, a 0, a 1] (b 3)
    = absDiff (nIdx [a 1] (a 0) + 2) (a 1 + 3)

/-- An accepted `tagV2PoolRun` satisfies `TagV2Closed`. -/
theorem tagV2Closed_of_run {N : ℕ} {f : Fin 8 → Fin N} {g : Fin 4 → Fin N} {w : Fin 8 → ℕ}
    {rest : List (Fin N)} (h : tagV2PoolRun (List.finRange N) f g = some (w, rest)) :
    TagV2Closed (fun i => (f i).val) (fun k => (g k).val) := by
  obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j6, p7, j5, p8, j7, p9,
    rt1, p10, rt2, p11, rt3,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, c0, c1, c2, c3⟩ :=
    tagV2PoolRun_eq_some_iff.mp h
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
  obtain ⟨n12, rfl, rfl, -⟩ := takeEntry_poolMinus d11 h12
  simp only [tagV2Join0, tagV2Join1, tagV2Join2, tagV2Join3, tagV2Numbers, tagV2Above,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, List.map_cons, List.map_nil]
    at c0 c1 c2 c3
  rw [natAbs_sub_eq_absDiff] at c1 c2 c3
  unfold TagV2Closed
  beta_reduce
  refine ⟨val_not_mem n2, val_not_mem n3, val_not_mem n4, val_not_mem n5, val_not_mem n6,
    val_not_mem n7, val_not_mem n8, val_not_mem n9, val_not_mem n10, val_not_mem n11,
    val_not_mem n12, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · have e : nIdx [] (f 1).val = (f 1).val := by simp [nIdx]
    rw [e] at c3
    omega

/-- **Kernel-friendly search over all `Opt2212f` arrangements.** Uses permutation invariance of
`nIdx` to pick the unordered pairs `E2 = {e_0, e_1}` (28 choices), `e_4` (6 choices), and
`E34 = {e_2, e_3}` (10 choices) first, pruning immediately on `t_0` after only `1,680` outer
states, then pruning on `t_1`, `t_2`, and `t_3`. Returns `true` when every accepted arrangement
satisfies `leaf`. -/
def tagV2Search (Gl Tl : List ℕ) (leaf : List ℕ → List ℕ → Bool) : Bool :=
  (Gl.sublistsLen 2).all fun E2 =>
  Gl.all fun e4 => stepN E2 e4 fun r4 =>
  let R3 := e4 :: E2
  let Gl' := Gl.filter fun x => !R3.contains x
  (Gl'.sublistsLen 2).all fun E34 =>
  let R5 := E34 ++ R3
  Tl.all fun t0 => stepN R5 t0 fun rt0 =>
  (rt0 != r4 + 3) ||
  let R6 := t0 :: R5
  let Gl'' := Gl'.filter fun x => !E34.contains x
  Gl''.all fun e6 => stepN R6 e6 fun r6 =>
  let R7 := e6 :: R6
  Gl''.all fun e5 => stepN R7 e5 fun r5 =>
  let R8 := e5 :: R7
  Gl''.all fun e7 => stepN R8 e7 fun _ =>
  let R9 := e7 :: R8
  Tl.all fun t1 => stepN R9 t1 fun rt1 =>
  (rt1 + 2 != absDiff (r5 + 4) (r6 + 5)) ||
  let R10 := t1 :: R9
  E34.all fun e3 => stepN R3 e3 fun r3 =>
  E34.all fun e2 => stepN (e3 :: R3) e2 fun r2 =>
  Tl.all fun t2 => stepN R10 t2 fun rt2 =>
  (rt2 + 1 != absDiff (r2 + 4) (r3 + 5)) ||
  let R11 := t2 :: R10
  E2.all fun e1 => stepN [] e1 fun r1 =>
  E2.all fun e0 => stepN [e1] e0 fun r0 =>
  Tl.all fun t3 => stepN R11 t3 fun rt3 =>
  (rt3 != absDiff (r0 + 2) (r1 + 3)) ||
  leaf [e0, e1, e2, e3, e4, e5, e6, e7] [t0, t1, t2, t3]

/-- **Soundness of `tagV2Search`.** If `tagV2Search Gl Tl leaf = true`, then every closed-form
arrangement `(a, b)` with openings in `Gl` and tags in `Tl` satisfies `leaf`. -/
theorem tagV2Search_sound {Gl Tl : List ℕ} {leaf : List ℕ → List ℕ → Bool}
    (hS : tagV2Search Gl Tl leaf = true) {a : Fin 8 → ℕ} {b : Fin 4 → ℕ}
    (ha : ∀ i, a i ∈ Gl) (hb : ∀ k, b k ∈ Tl) (hc : TagV2Closed a b) :
    leaf [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7] [b 0, b 1, b 2, b 3] = true := by
  obtain ⟨n0, n4, n3, n2, nb0, n6, n5, n7, nb1, nb2, nb3, c0, c1, c2, c3⟩ := hc
  have hE2n : [a 0, a 1].Nodup := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at n0
    simp [n0]
  obtain ⟨E2, hE2p, hE2s⟩ := List.subperm_of_subset hE2n (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ha _)
  have hE2 : E2 ∈ Gl.sublistsLen 2 :=
    List.mem_sublistsLen.mpr ⟨hE2s, by simp [hE2p.length_eq]⟩
  have hP3 : (a 4 :: E2).Perm [a 4, a 0, a 1] := hE2p.cons (a 4)
  have hmemGl' : ∀ x, x ∈ Gl → x ∉ [a 4, a 0, a 1] →
      x ∈ Gl.filter (fun y => !(a 4 :: E2).contains y) := by
    intro x hx hnot
    refine List.mem_filter.mpr ⟨hx, ?_⟩
    have : x ∉ a 4 :: E2 := fun hm => hnot (hP3.mem_iff.mp hm)
    simpa [List.contains_iff_mem] using this
  have hE34n : [a 2, a 3].Nodup := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n2
    simp [n2.1]
  have ha2_not3 : a 2 ∉ [a 4, a 0, a 1] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n2 ⊢
    exact n2.2
  obtain ⟨E34, hE34p, hE34s⟩ := List.subperm_of_subset hE34n (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hmemGl' (a 2) (ha 2) ha2_not3
    · exact hmemGl' (a 3) (ha 3) n3)
  have hE34 : E34 ∈ (Gl.filter fun y => !(a 4 :: E2).contains y).sublistsLen 2 :=
    List.mem_sublistsLen.mpr ⟨hE34s, by simp [hE34p.length_eq]⟩
  have hP5 : (E34 ++ a 4 :: E2).Perm [a 2, a 3, a 4, a 0, a 1] := hE34p.append hP3
  have hP6 := hP5.cons (b 0)
  have hP7 := hP6.cons (a 6)
  have hP8 := hP7.cons (a 5)
  have hP9 := hP8.cons (a 7)
  have hP10 := hP9.cons (b 1)
  have hP11 := hP10.cons (b 2)
  have hmemGl'' : ∀ x, x ∈ Gl → x ∉ [a 2, a 3, a 4, a 0, a 1] →
      x ∈ (Gl.filter fun y => !(a 4 :: E2).contains y).filter (fun y => !E34.contains y) := by
    intro x hx hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    refine List.mem_filter.mpr ⟨hmemGl' x hx (by simp [hnot.2.2]), ?_⟩
    have : x ∉ E34 := fun hm => by
      have hm' := hE34p.mem_iff.mp hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with rfl | rfl
      · exact hnot.1 rfl
      · exact hnot.2.1 rfl
    simpa [List.contains_iff_mem] using this
  have ha6_not5 : a 6 ∉ [a 2, a 3, a 4, a 0, a 1] := fun hm => n6 (List.mem_cons_of_mem _ hm)
  have ha5_not5 : a 5 ∉ [a 2, a 3, a 4, a 0, a 1] :=
    fun hm => n5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have ha7_not5 : a 7 ∉ [a 2, a 3, a 4, a 0, a 1] :=
    fun hm => n7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
  have s1 := List.all_eq_true.mp hS E2 hE2
  have s2 := stepN_elim (List.all_eq_true.mp s1 (a 4) (ha 4)) (by rw [hE2p.mem_iff]; exact n4)
  have s3 := List.all_eq_true.mp s2 E34 hE34
  have s4 := stepN_elim (List.all_eq_true.mp s3 (b 0) (hb 0)) (by rw [hP5.mem_iff]; exact nb0)
  have s5 := guard_elim s4 (by rw [nIdx_perm hP5, nIdx_perm hE2p]; exact c0)
  have s6 := stepN_elim (List.all_eq_true.mp s5 (a 6) (hmemGl'' (a 6) (ha 6) ha6_not5))
    (by rw [hP6.mem_iff]; exact n6)
  have s7 := stepN_elim (List.all_eq_true.mp s6 (a 5) (hmemGl'' (a 5) (ha 5) ha5_not5))
    (by rw [hP7.mem_iff]; exact n5)
  have s8 := stepN_elim (List.all_eq_true.mp s7 (a 7) (hmemGl'' (a 7) (ha 7) ha7_not5))
    (by rw [hP8.mem_iff]; exact n7)
  have s9 := stepN_elim (List.all_eq_true.mp s8 (b 1) (hb 1)) (by rw [hP9.mem_iff]; exact nb1)
  have s10 := guard_elim s9 (by rw [nIdx_perm hP9, nIdx_perm hP7, nIdx_perm hP6]; exact c1)
  have s11 := stepN_elim (List.all_eq_true.mp s10 (a 3) (hE34p.mem_iff.mpr (by simp)))
    (by rw [hP3.mem_iff]; exact n3)
  have s12 := stepN_elim (List.all_eq_true.mp s11 (a 2) (hE34p.mem_iff.mpr (by simp)))
    (by rw [(hP3.cons (a 3)).mem_iff]; exact n2)
  have s13 := stepN_elim (List.all_eq_true.mp s12 (b 2) (hb 2)) (by rw [hP10.mem_iff]; exact nb2)
  have s14 := guard_elim s13
    (by rw [nIdx_perm hP10, nIdx_perm (hP3.cons (a 3)), nIdx_perm hP3]; exact c2)
  have s15 := stepN_elim (List.all_eq_true.mp s14 (a 1) (hE2p.mem_iff.mpr (by simp)))
    List.not_mem_nil
  have s16 := stepN_elim (List.all_eq_true.mp s15 (a 0) (hE2p.mem_iff.mpr (by simp))) n0
  have s17 := stepN_elim (List.all_eq_true.mp s16 (b 3) (hb 3)) (by rw [hP11.mem_iff]; exact nb3)
  exact guard_elim s17 (by rw [nIdx_perm hP11, nIdx_nil]; exact c3)

/-- The values of an `Opt2212f` arrangement pair `(f, g)` as lists of naturals. -/
def pairValsV2 {N : ℕ} (p : (Fin 8 → Fin N) × (Fin 4 → Fin N)) : List ℕ × List ℕ :=
  (List.ofFn fun i => (p.1 i).val, List.ofFn fun k => (p.2 k).val)

theorem pairValsV2_injective {N : ℕ} : Function.Injective (pairValsV2 (N := N)) := by
  rintro ⟨f, g⟩ ⟨f', g'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e1 := List.ofFn_injective h1
  have e2 := List.ofFn_injective h2
  exact Prod.ext (funext fun i => Fin.ext (congrFun e1 i)) (funext fun k => Fin.ext (congrFun e2 k))

/-- **Exact arrangement count from `tagV2Search`.** If the search finds no accepted pair outside
`L`, every pair in `L` is a valid arrangement, and `L` has no duplicates, then
`tagV2ArrangementCount N G Tg = L.length`. -/
theorem tagV2ArrangementCount_eq_of_search {N : ℕ} {G Tg : Finset (Fin N)} (Gl Tl : List ℕ)
    (L : List ((Fin 8 → Fin N) × (Fin 4 → Fin N)))
    (hG : ∀ x ∈ G, x.val ∈ Gl) (hT : ∀ x ∈ Tg, x.val ∈ Tl)
    (hS : tagV2Search Gl Tl (fun es ts => (L.map pairValsV2).contains (es, ts)) = true)
    (hL : ∀ p ∈ L, IsTagV2Arrangement N G Tg p.1 p.2) (hnd : (L.map pairValsV2).Nodup) :
    tagV2ArrangementCount N G Tg = L.length := by
  have hset : (univ.filter fun p : (Fin 8 → Fin N) × (Fin 4 → Fin N) =>
      IsTagV2Arrangement N G Tg p.1 p.2) = L.toFinset := by
    ext p
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨-, himg, -, hTg, hacc⟩
      obtain ⟨w, rest, hrun⟩ := tagV2Accepts_iff.mp hacc
      have hs := tagV2Search_sound hS
        (fun i => hG _ (himg ▸ mem_image_of_mem _ (mem_univ i))) (fun k => hT _ (hTg k))
        (tagV2Closed_of_run hrun)
      have hm : pairValsV2 p ∈ L.map pairValsV2 := by
        simpa [pairValsV2, List.ofFn_succ] using hs
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
      exact pairValsV2_injective hqp ▸ hq
    · exact hL p
  rw [tagV2ArrangementCount, hset, List.toFinset_card_of_nodup (List.Nodup.of_map _ hnd)]

end TagV2ClosedAndSearch


/-! ### Dual-bank structure (`N = 114, K = 41, N_SHARED = 73`) and cross-bank non-replay -/

section DualBank

/-- Global commitment identifier of a dual-bank vault: `nShared` shared commitments visible to
both banks plus `kPriv` private commitments for Bank 0 (`b = true`, `OP_IF`) and `kPriv` private
commitments for Bank 1 (`b = false`, `OP_ELSE`). -/
inductive BankEntry (nShared kPriv : ℕ) : Type
  | shared (i : Fin nShared)
  | priv (b : Bool) (i : Fin kPriv)
  deriving DecidableEq

/-- Equivalence between `BankEntry nShared kPriv` and `Fin nShared ⊕ (Bool × Fin kPriv)`. -/
def bankEntryEquiv (nShared kPriv : ℕ) :
    BankEntry nShared kPriv ≃ Fin nShared ⊕ (Bool × Fin kPriv) where
  toFun
    | .shared i => Sum.inl i
    | .priv b i => Sum.inr (b, i)
  invFun
    | Sum.inl i => .shared i
    | Sum.inr (b, i) => .priv b i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | ⟨b, i⟩ <;> rfl

instance (nShared kPriv : ℕ) : Fintype (BankEntry nShared kPriv) :=
  Fintype.ofEquiv _ (bankEntryEquiv nShared kPriv).symm

/-- Total distinct commitments in a dual-bank vault: `nShared + 2 · kPriv` (`155` for `73, 41`). -/
theorem card_bankEntry (nShared kPriv : ℕ) :
    Fintype.card (BankEntry nShared kPriv) = nShared + 2 * kPriv := by
  rw [Fintype.card_congr (bankEntryEquiv nShared kPriv), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]

/-- Embed a local pool index `x : Fin (nShared + kPriv)` of Bank `b` (`true` = Bank 0 / `IF`,
`false` = Bank 1 / `ELSE`) into the global commitment universe: indices `< nShared` map to
`shared`, and indices `≥ nShared` map to `priv b`. -/
def bankEmbed {nShared kPriv : ℕ} (b : Bool) (x : Fin (nShared + kPriv)) :
    BankEntry nShared kPriv :=
  if h : x.val < nShared then
    .shared ⟨x.val, h⟩
  else
    .priv b ⟨x.val - nShared, by omega⟩

theorem bankEmbed_injective {nShared kPriv : ℕ} (b : Bool) :
    Function.Injective (bankEmbed (nShared := nShared) (kPriv := kPriv) b) := by
  intro x y h
  unfold bankEmbed at h
  by_cases hx : x.val < nShared <;> by_cases hy : y.val < nShared <;>
    simp only [hx, hy, ↓reduceDIte, BankEntry.shared.injEq, BankEntry.priv.injEq,
      Fin.mk.injEq, true_and, reduceCtorEq] at h
  · exact Fin.ext h
  · exact Fin.ext (by omega)

/-- The set of shared commitments in the global vault (`card = nShared`). -/
def sharedSet (nShared kPriv : ℕ) : Finset (BankEntry nShared kPriv) :=
  univ.image BankEntry.shared

/-- The set of private commitments belonging exclusively to Bank `b` (`card = kPriv`). -/
def privateSet (nShared kPriv : ℕ) (b : Bool) : Finset (BankEntry nShared kPriv) :=
  univ.image (BankEntry.priv b)

/-- The active `N = nShared + kPriv` commitment pool of Bank `b` in the global vault. -/
def bankSet (nShared kPriv : ℕ) (b : Bool) : Finset (BankEntry nShared kPriv) :=
  univ.image (bankEmbed b)

theorem bankSet_eq_union (nShared kPriv : ℕ) (b : Bool) :
    bankSet nShared kPriv b = sharedSet nShared kPriv ∪ privateSet nShared kPriv b := by
  ext e
  simp only [bankSet, sharedSet, privateSet, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    unfold bankEmbed
    split_ifs with h
    · exact Or.inl ⟨⟨x.val, h⟩, rfl⟩
    · exact Or.inr ⟨⟨x.val - nShared, by omega⟩, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      simp [bankEmbed, i.isLt]
    · refine ⟨⟨nShared + i.val, by omega⟩, ?_⟩
      simp [bankEmbed]

theorem disjoint_private_bank_other (nShared kPriv : ℕ) (b : Bool) :
    Disjoint (privateSet nShared kPriv b) (bankSet nShared kPriv (!b)) := by
  rw [bankSet_eq_union, disjoint_union_right]
  refine ⟨?_, ?_⟩
  · rw [disjoint_left]
    intro e h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.mp h1
    obtain ⟨j, -, hj⟩ := mem_image.mp h2
    simp at hj
  · rw [disjoint_left]
    intro e h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.mp h1
    obtain ⟨j, -, hj⟩ := mem_image.mp h2
    have hneq : (!b) ≠ b := Bool.not_ne_self b
    simp [hneq] at hj

theorem bankSet_inter (nShared kPriv : ℕ) :
    bankSet nShared kPriv true ∩ bankSet nShared kPriv false = sharedSet nShared kPriv := by
  ext e
  rw [mem_inter, bankSet_eq_union, bankSet_eq_union]
  simp only [mem_union, sharedSet, privateSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨h1 | ⟨i, rfl⟩, h2 | ⟨j, hj⟩⟩
    · exact h1
    · exact h1
    · exact h2
    · simp at hj
  · intro h
    exact ⟨Or.inl h, Or.inl h⟩

theorem card_sharedSet (nShared kPriv : ℕ) : (sharedSet nShared kPriv).card = nShared := by
  rw [sharedSet, card_image_of_injective _ (fun _ _ h => by simpa using h), card_univ,
    Fintype.card_fin]

theorem card_privateSet (nShared kPriv : ℕ) (b : Bool) :
    (privateSet nShared kPriv b).card = kPriv := by
  rw [privateSet, card_image_of_injective _ (fun _ _ h => by simpa using h), card_univ,
    Fintype.card_fin]

theorem card_bankSet (nShared kPriv : ℕ) (b : Bool) :
    (bankSet nShared kPriv b).card = nShared + kPriv := by
  rw [bankSet, card_image_of_injective _ (bankEmbed_injective b), card_univ, Fintype.card_fin]

theorem bankEmbed_mem_private_of_ge {nShared kPriv : ℕ} (b : Bool) {x : Fin (nShared + kPriv)}
    (hx : nShared ≤ x.val) : bankEmbed b x ∈ privateSet nShared kPriv b := by
  have hnot : ¬ x.val < nShared := Nat.not_lt.mpr hx
  simp only [bankEmbed, hnot, ↓reduceDIte, privateSet, mem_image, mem_univ, true_and]
  exact ⟨⟨x.val - nShared, by omega⟩, rfl⟩

/-- At least one opened gate entry lies in the private region `nShared .. N - 1`. -/
def hasPrivateOpening (nShared : ℕ) {N : ℕ} (G : Finset (Fin N)) : Prop :=
  ∃ x ∈ G, nShared ≤ x.val

/-- At least one revealed tag lies in the private region `nShared .. N - 1`. -/
def hasPrivateTag (nShared : ℕ) {N : ℕ} (Tg : Finset (Fin N)) : Prop :=
  ∃ x ∈ Tg, nShared ≤ x.val

/-- Strict cross-bank `has_private` predicate of `tags_v2.rs`: at least one opened entry OR
revealed tag lies in the private region `nShared .. N - 1`. -/
def hasPrivate (nShared : ℕ) {N : ℕ} (G Tg : Finset (Fin N)) : Prop :=
  hasPrivateOpening nShared G ∨ hasPrivateTag nShared Tg

/-- Canonical branch predicate of `tags_v2.rs`: Bank 0 (`branchIf = true`) is always canonical;
Bank 1 (`branchIf = false`) is canonical only when at least one gate opening is private. -/
def branchIsCanonical (nShared : ℕ) {N : ℕ} (G : Finset (Fin N)) (branchIf : Bool) : Prop :=
  branchIf = true ∨ hasPrivateOpening nShared G

instance (nShared : ℕ) {N : ℕ} (G : Finset (Fin N)) : Decidable (hasPrivateOpening nShared G) := by
  unfold hasPrivateOpening; infer_instance

instance (nShared : ℕ) {N : ℕ} (Tg : Finset (Fin N)) : Decidable (hasPrivateTag nShared Tg) := by
  unfold hasPrivateTag; infer_instance

instance (nShared : ℕ) {N : ℕ} (G Tg : Finset (Fin N)) : Decidable (hasPrivate nShared G Tg) := by
  unfold hasPrivate; infer_instance

instance (nShared : ℕ) {N : ℕ} (G : Finset (Fin N)) (branchIf : Bool) :
    Decidable (branchIsCanonical nShared G branchIf) := by
  unfold branchIsCanonical; infer_instance

/-- When all 8 gate openings are shared, Bank 0 (`true`) is the unique canonical branch. -/
theorem branchIsCanonical_unique_allShared {nShared N : ℕ} {G : Finset (Fin N)}
    (hshared : ¬ hasPrivateOpening nShared G) {b : Bool}
    (hcan : branchIsCanonical nShared G b) : b = true :=
  hcan.resolve_right hshared

/-- **Dual-bank cross-replay impossibility (private opening).**
If a disclosed 8-opening set `G` from Bank `b` contains at least one entry from `private_b`, then:
1. At most `7` of those disclosed openings lie in Bank `!b`;
2. Any accepting `8`-opening Bank `!b` witness `(f', g')` MUST open at least one undisclosed
   commitment outside `G.image (bankEmbed b)`. -/
theorem dualBank_no_cross_replay {nShared kPriv : ℕ} (b : Bool)
    {G : Finset (Fin (nShared + kPriv))} (hcard : G.card = 8)
    (hpriv : hasPrivateOpening nShared G) :
    (G.image (bankEmbed b) ∩ bankSet nShared kPriv (!b)).card ≤ 7 ∧
      ∀ (f' : Fin 8 → Fin (nShared + kPriv)) (g' : Fin 4 → Fin (nShared + kPriv)),
        TagV2Accepts (nShared + kPriv) f' g' →
        ∃ i : Fin 8, bankEmbed (!b) (f' i) ∉ G.image (bankEmbed b) := by
  obtain ⟨x, hxG, hxge⟩ := hpriv
  have hmemG : bankEmbed b x ∈ G.image (bankEmbed b) := mem_image_of_mem _ hxG
  have hnotB : bankEmbed b x ∉ bankSet nShared kPriv (!b) :=
    disjoint_left.mp (disjoint_private_bank_other nShared kPriv b)
      (bankEmbed_mem_private_of_ge b hxge)
  have hssub : G.image (bankEmbed b) ∩ bankSet nShared kPriv (!b) ⊂ G.image (bankEmbed b) := by
    rw [ssubset_iff_subset_ne]
    refine ⟨inter_subset_left, fun heq => hnotB ?_⟩
    have : bankEmbed b x ∈ G.image (bankEmbed b) ∩ bankSet nShared kPriv (!b) := heq.symm ▸ hmemG
    exact (mem_inter.mp this).2
  have hcardG : (G.image (bankEmbed b)).card = 8 := by
    rw [card_image_of_injective _ (bankEmbed_injective b), hcard]
  have hle7 : (G.image (bankEmbed b) ∩ bankSet nShared kPriv (!b)).card ≤ 7 := by
    have hlt := card_lt_card hssub
    omega
  refine ⟨hle7, fun f' g' hacc => ?_⟩
  by_contra hno
  push Not at hno
  let G' := (univ.image f').image (bankEmbed (!b))
  have hG'sub : G' ⊆ G.image (bankEmbed b) ∩ bankSet nShared kPriv (!b) := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp he
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    exact mem_inter.mpr ⟨hno i, mem_image_of_mem _ (mem_univ _)⟩
  have hG'card : G'.card = 8 := by
    rw [card_image_of_injective _ (bankEmbed_injective (!b)), card_gates_of_tagV2Accepts hacc]
  have h8le7 := (card_le_card hG'sub).trans hle7
  omega

/-- **Full dual-bank cross-replay impossibility under `hasPrivate` (opening OR tag private).**
If an accepting Bank `b` disclosure `(G, Tg)` satisfies `hasPrivate nShared G Tg` (the exact check
enforced by `tags_v2.rs::has_private`), then at most `11` of its `12` disclosed commitments lie in
Bank `!b`. Consequently, NO accepting Bank `!b` witness `(f', g')` can be formed solely from the
disclosed openings and tags (even after hashing opened scalars forward): it must use either an
undisclosed opening outside `G` or an undisclosed tag outside `G ∪ Tg`. -/
theorem dualBank_no_cross_replay_hasPrivate {nShared kPriv : ℕ} (b : Bool)
    {es : Fin 8 → Fin (nShared + kPriv)} {ts : Fin 4 → Fin (nShared + kPriv)}
    (hacc : TagV2Accepts (nShared + kPriv) es ts)
    (hpriv : hasPrivate nShared (univ.image es) (univ.image ts)) :
    ((univ.image es ∪ univ.image ts).image (bankEmbed b) ∩ bankSet nShared kPriv (!b)).card ≤ 11 ∧
      ∀ (f' : Fin 8 → Fin (nShared + kPriv)) (g' : Fin 4 → Fin (nShared + kPriv)),
        TagV2Accepts (nShared + kPriv) f' g' →
        (∃ i : Fin 8, bankEmbed (!b) (f' i) ∉ (univ.image es).image (bankEmbed b)) ∨
        (∃ k : Fin 4, bankEmbed (!b) (g' k) ∉ (univ.image es ∪ univ.image ts).image (bankEmbed b)) := by
  let U := univ.image es ∪ univ.image ts
  have hUcard : (U.image (bankEmbed b)).card = 12 := by
    rw [card_image_of_injective _ (bankEmbed_injective b), card_used_of_tagV2Accepts hacc]
  have hx : ∃ x ∈ U, nShared ≤ x.val := by
    rcases hpriv with ⟨x, hx, hge⟩ | ⟨x, hx, hge⟩
    · exact ⟨x, mem_union_left _ hx, hge⟩
    · exact ⟨x, mem_union_right _ hx, hge⟩
  obtain ⟨x, hxU, hxge⟩ := hx
  have hmemU : bankEmbed b x ∈ U.image (bankEmbed b) := mem_image_of_mem _ hxU
  have hnotB : bankEmbed b x ∉ bankSet nShared kPriv (!b) :=
    disjoint_left.mp (disjoint_private_bank_other nShared kPriv b)
      (bankEmbed_mem_private_of_ge b hxge)
  have hssub : U.image (bankEmbed b) ∩ bankSet nShared kPriv (!b) ⊂ U.image (bankEmbed b) := by
    rw [ssubset_iff_subset_ne]
    refine ⟨inter_subset_left, fun heq => hnotB ?_⟩
    have : bankEmbed b x ∈ U.image (bankEmbed b) ∩ bankSet nShared kPriv (!b) := heq.symm ▸ hmemU
    exact (mem_inter.mp this).2
  have hle11 : (U.image (bankEmbed b) ∩ bankSet nShared kPriv (!b)).card ≤ 11 := by
    have hlt := card_lt_card hssub
    omega
  refine ⟨hle11, fun f' g' hacc' => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hopen, htag⟩ := hno
  let U' := (univ.image f' ∪ univ.image g').image (bankEmbed (!b))
  have hU'sub : U' ⊆ U.image (bankEmbed b) ∩ bankSet nShared kPriv (!b) := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp he
    refine mem_inter.mpr ⟨?_, mem_image_of_mem _ (mem_univ _)⟩
    rcases mem_union.mp hy with hf | hg
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hf
      have hi := hopen i
      obtain ⟨z, hz, hze⟩ := mem_image.mp hi
      exact hze ▸ mem_image_of_mem _ (mem_union_left _ hz)
    · obtain ⟨k, -, rfl⟩ := mem_image.mp hg
      exact htag k
  have hU'card : U'.card = 12 := by
    rw [card_image_of_injective _ (bankEmbed_injective (!b)), card_used_of_tagV2Accepts hacc']
  have h12le11 := (card_le_card hU'sub).trans hle11
  omega

/-- Number of injective 8-tuples with image inside a finset `S` equals `(S.card)_8`. -/
theorem card_injective_tuples_in {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    (univ.filter fun f : Fin 8 → α => Function.Injective f ∧ ∀ i, f i ∈ S).card
      = Nat.descFactorial S.card 8 := by
  have heq : Fintype.card (Fin 8 ↪ S) = Nat.descFactorial S.card 8 := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  rw [← heq]
  refine Fintype.card_of_subtype _ (fun _ => Iff.rfl) |>.symm.trans ?_
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨f, hf⟩ => ⟨fun i => ⟨f i, (mem_filter.mp hf).2.2 i⟩, fun i j h =>
        (mem_filter.mp hf).2.1 (congrArg Subtype.val h)⟩
      invFun := fun e => ⟨fun i => (e i).val, mem_filter.mpr ⟨mem_univ _,
        fun i j h => e.injective (Subtype.ext h), fun i => (e i).property⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

/-- **Exact dual-bank ordered 8-tuple count.** The union of Bank 0's injective 8-tuples and Bank 1's
injective 8-tuples has cardinality `2 · (N)_8 - (N_SHARED)_8`. -/
theorem dualBank_tuple_count (nShared kPriv : ℕ) :
    ((univ.filter fun f : Fin 8 → BankEntry nShared kPriv =>
        Function.Injective f ∧ ∀ i, f i ∈ bankSet nShared kPriv true) ∪
     (univ.filter fun f : Fin 8 → BankEntry nShared kPriv =>
        Function.Injective f ∧ ∀ i, f i ∈ bankSet nShared kPriv false)).card
      = 2 * Nat.descFactorial (nShared + kPriv) 8 - Nat.descFactorial nShared 8 := by
  set S0 := univ.filter fun f : Fin 8 → BankEntry nShared kPriv =>
    Function.Injective f ∧ ∀ i, f i ∈ bankSet nShared kPriv true
  set S1 := univ.filter fun f : Fin 8 → BankEntry nShared kPriv =>
    Function.Injective f ∧ ∀ i, f i ∈ bankSet nShared kPriv false
  have h0 : S0.card = Nat.descFactorial (nShared + kPriv) 8 := by
    rw [card_injective_tuples_in, card_bankSet]
  have h1 : S1.card = Nat.descFactorial (nShared + kPriv) 8 := by
    rw [card_injective_tuples_in, card_bankSet]
  have hinter : S0 ∩ S1 = univ.filter fun f : Fin 8 → BankEntry nShared kPriv =>
      Function.Injective f ∧ ∀ i, f i ∈ sharedSet nShared kPriv := by
    ext f
    simp only [S0, S1, mem_inter, mem_filter, mem_univ, true_and, ← bankSet_inter]
    constructor
    · rintro ⟨⟨hinj, h0'⟩, ⟨-, h1'⟩⟩
      exact ⟨hinj, fun i => ⟨h0' i, h1' i⟩⟩
    · rintro ⟨hinj, h'⟩
      exact ⟨⟨hinj, fun i => (h' i).1⟩, ⟨hinj, fun i => (h' i).2⟩⟩
  have hI : (S0 ∩ S1).card = Nat.descFactorial nShared 8 := by
    rw [hinter, card_injective_tuples_in, card_sharedSet]
  have hu := card_union_add_card_inter S0 S1
  omega

end DualBank


/-! ### Cross-check vectors against `src/tags_v2.rs`

Vectors 1 to 12 are the first 12 draws of `random.Random(114).sample(range(114), 8)`.
Vector 13 is the first draw from `random.Random(2026)` with `μ ≥ 3` (`μ = 5`, where Rust
`arrangements_cap2` saturates at `2`).
Vector 14 has all-shared openings and all-shared tags (`μ = 1`, rejected by `has_private`).
Vector 15 has all-shared openings and a private tag (`μ = 1`, accepted by `has_private`, canonical
only on Bank 0 / `OP_IF`).

Every vector below was cross-checked directly against `eval_schedule`, `entries_of`, `has_private`,
`branch_is_canonical`, and `arrangements_cap2` in `src/tags_v2.rs`. -/

section CrossCheck

/-- Helper: when `tagV2Eval` returns `none`, no tag vector is accepted by `TagV2Accepts`. -/
theorem not_tagV2Accepts_of_eval_none {N : ℕ} {es : Fin 8 → Fin N}
    (h : tagV2Eval (List.finRange N) es = none) (ts : Fin 4 → Fin N) :
    ¬ TagV2Accepts N es ts := by
  intro hacc
  obtain ⟨w, rest, hrun⟩ := tagV2Accepts_iff.mp hacc
  have he := tagV2Eval_of_tagV2PoolRun hrun
  rw [h] at he
  cases he

/-- Vector 1: `tags = [91, 50, 33, 48]`, `w = [32, 75, 16, 47, 89, 33, 81, 77]`, `μ = 1`,
`has_private = true`, canonical on both banks. -/
def tagV2Vec01 : Fin 8 → Fin 114 := ![30, 72, 12, 43, 85, 31, 80, 79]
def tagV2Vec01Tags : Fin 4 → Fin 114 := ![91, 50, 33, 48]

theorem tagV2Vec01_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec01 tagV2Vec01Tags).map (fun r => List.ofFn r.1)
      = some [32, 75, 16, 47, 89, 33, 81, 77] := by decide +kernel

theorem tagV2Vec01_accepts : TagV2Accepts 114 tagV2Vec01 tagV2Vec01Tags := by decide +kernel

theorem tagV2Vec01_priv :
    hasPrivateOpening 73 (univ.image tagV2Vec01)
    ∧ hasPrivate 73 (univ.image tagV2Vec01) (univ.image tagV2Vec01Tags)
    ∧ branchIsCanonical 73 (univ.image tagV2Vec01) true
    ∧ branchIsCanonical 73 (univ.image tagV2Vec01) false := by decide +kernel

theorem tagV2Vec01_count :
    tagV2ArrangementCount 114 (univ.image tagV2Vec01) (univ.image tagV2Vec01Tags) = 1 :=
  tagV2ArrangementCount_eq_of_search [30, 72, 12, 43, 85, 31, 80, 79] [91, 50, 33, 48]
    [(tagV2Vec01, tagV2Vec01Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTagV2Arrangement_self tagV2Vec01_accepts) (by decide +kernel)

/-- Vector 2: `tags = [92, 38, 1, 17]`, `w = [8, 22, 68, 70, 90, 39, 75, 10]`, `μ = 1`. -/
def tagV2Vec02 : Fin 8 → Fin 114 := ![6, 19, 66, 67, 86, 37, 74, 8]
def tagV2Vec02Tags : Fin 4 → Fin 114 := ![92, 38, 1, 17]

theorem tagV2Vec02_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec02 tagV2Vec02Tags).map (fun r => List.ofFn r.1)
      = some [8, 22, 68, 70, 90, 39, 75, 10] := by decide +kernel

theorem tagV2Vec02_accepts : TagV2Accepts 114 tagV2Vec02 tagV2Vec02Tags := by decide +kernel

theorem tagV2Vec02_count :
    tagV2ArrangementCount 114 (univ.image tagV2Vec02) (univ.image tagV2Vec02Tags) = 1 :=
  tagV2ArrangementCount_eq_of_search [6, 19, 66, 67, 86, 37, 74, 8] [92, 38, 1, 17]
    [(tagV2Vec02, tagV2Vec02Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTagV2Arrangement_self tagV2Vec02_accepts) (by decide +kernel)

/-- Vector 3: `tags = [48, 74, 53, 41]`, `w = [70, 110, 101, 51, 49, 89, 18, 102]`, `μ = 1`. -/
def tagV2Vec03 : Fin 8 → Fin 114 := ![68, 107, 100, 47, 43, 90, 13, 106]
def tagV2Vec03Tags : Fin 4 → Fin 114 := ![48, 74, 53, 41]

theorem tagV2Vec03_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec03 tagV2Vec03Tags).map (fun r => List.ofFn r.1)
      = some [70, 110, 101, 51, 49, 89, 18, 102] := by decide +kernel

theorem tagV2Vec03_accepts : TagV2Accepts 114 tagV2Vec03 tagV2Vec03Tags := by decide +kernel

theorem tagV2Vec03_count :
    tagV2ArrangementCount 114 (univ.image tagV2Vec03) (univ.image tagV2Vec03Tags) = 1 :=
  tagV2ArrangementCount_eq_of_search [68, 107, 100, 47, 43, 90, 13, 106] [48, 74, 53, 41]
    [(tagV2Vec03, tagV2Vec03Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTagV2Arrangement_self tagV2Vec03_accepts) (by decide +kernel)

/-- Vector 4: `tags = [18, 22, 6, 102]`, `w = [13, 104, 60, 53, 19, 75, 96, 65]`, `μ = 1`. -/
def tagV2Vec04 : Fin 8 → Fin 114 := ![11, 101, 59, 50, 14, 76, 96, 67]
def tagV2Vec04Tags : Fin 4 → Fin 114 := ![18, 22, 6, 102]

theorem tagV2Vec04_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec04 tagV2Vec04Tags).map (fun r => List.ofFn r.1)
      = some [13, 104, 60, 53, 19, 75, 96, 65] := by decide +kernel

theorem tagV2Vec04_accepts : TagV2Accepts 114 tagV2Vec04 tagV2Vec04Tags := by decide +kernel

theorem tagV2Vec04_count :
    tagV2ArrangementCount 114 (univ.image tagV2Vec04) (univ.image tagV2Vec04Tags) = 1 :=
  tagV2ArrangementCount_eq_of_search [11, 101, 59, 50, 14, 76, 96, 67] [18, 22, 6, 102]
    [(tagV2Vec04, tagV2Vec04Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTagV2Arrangement_self tagV2Vec04_accepts) (by decide +kernel)

/-- Vector 5: `eval_schedule` returns `none` (out-of-range join). -/
def tagV2Vec05 : Fin 8 → Fin 114 := ![38, 113, 47, 67, 111, 95, 86, 55]

theorem tagV2Vec05_reject :
    tagV2Eval (List.finRange 114) tagV2Vec05 = none := by decide +kernel

theorem tagV2Vec05_no_tags (ts : Fin 4 → Fin 114) : ¬ TagV2Accepts 114 tagV2Vec05 ts :=
  not_tagV2Accepts_of_eval_none tagV2Vec05_reject ts

/-- Vector 6: `tags = [86, 69, 33, 19]`, `w = [80, 61, 33, 65, 84, 100, 33, 105]`, `μ = 1`. -/
def tagV2Vec06 : Fin 8 → Fin 114 := ![79, 58, 29, 61, 80, 103, 28, 110]
def tagV2Vec06Tags : Fin 4 → Fin 114 := ![86, 69, 33, 19]

theorem tagV2Vec06_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec06 tagV2Vec06Tags).map (fun r => List.ofFn r.1)
      = some [80, 61, 33, 65, 84, 100, 33, 105] := by decide +kernel

theorem tagV2Vec06_accepts : TagV2Accepts 114 tagV2Vec06 tagV2Vec06Tags := by decide +kernel

theorem tagV2Vec06_count :
    tagV2ArrangementCount 114 (univ.image tagV2Vec06) (univ.image tagV2Vec06Tags) = 1 :=
  tagV2ArrangementCount_eq_of_search [79, 58, 29, 61, 80, 103, 28, 110] [86, 69, 33, 19]
    [(tagV2Vec06, tagV2Vec06Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTagV2Arrangement_self tagV2Vec06_accepts) (by decide +kernel)

/-- Vector 7: `eval_schedule` returns `none`. -/
def tagV2Vec07 : Fin 8 → Fin 114 := ![105, 42, 72, 38, 87, 12, 10, 111]

theorem tagV2Vec07_reject :
    tagV2Eval (List.finRange 114) tagV2Vec07 = none := by decide +kernel

theorem tagV2Vec07_no_tags (ts : Fin 4 → Fin 114) : ¬ TagV2Accepts 114 tagV2Vec07 ts :=
  not_tagV2Accepts_of_eval_none tagV2Vec07_reject ts

/-- Vector 8: `eval_schedule` returns `none`. -/
def tagV2Vec08 : Fin 8 → Fin 114 := ![17, 73, 84, 82, 32, 44, 21, 97]

theorem tagV2Vec08_reject :
    tagV2Eval (List.finRange 114) tagV2Vec08 = none := by decide +kernel

theorem tagV2Vec08_no_tags (ts : Fin 4 → Fin 114) : ¬ TagV2Accepts 114 tagV2Vec08 ts :=
  not_tagV2Accepts_of_eval_none tagV2Vec08_reject ts

/-- Vector 9: `tags = [48, 56, 39, 38]`, `w = [68, 103, 28, 65, 49, 14, 67, 19]`, `μ = 2`. -/
def tagV2Vec09 : Fin 8 → Fin 114 := ![66, 100, 24, 61, 43, 10, 67, 17]
def tagV2Vec09Tags : Fin 4 → Fin 114 := ![48, 56, 39, 38]

theorem tagV2Vec09_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec09 tagV2Vec09Tags).map (fun r => List.ofFn r.1)
      = some [68, 103, 28, 65, 49, 14, 67, 19] := by decide +kernel

theorem tagV2Vec09_count :
    tagV2ArrangementCount 114 (univ.image tagV2Vec09) (univ.image tagV2Vec09Tags) = 2 := by
  have p1 : IsTagV2Arrangement 114 (univ.image tagV2Vec09) (univ.image tagV2Vec09Tags)
      ![66, 100, 24, 61, 43, 10, 67, 17] ![48, 56, 39, 38] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p2 : IsTagV2Arrangement 114 (univ.image tagV2Vec09) (univ.image tagV2Vec09Tags)
      ![66, 100, 10, 61, 43, 67, 24, 17] ![48, 38, 56, 39] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagV2ArrangementCount_eq_of_search [66, 100, 24, 61, 43, 10, 67, 17] [48, 56, 39, 38]
    [(![66, 100, 24, 61, 43, 10, 67, 17], ![48, 56, 39, 38]),
     (![66, 100, 10, 61, 43, 67, 24, 17], ![48, 38, 56, 39])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

/-- Vector 10: `tags = [11, 31, 71, 33]`, `w = [14, 41, 107, 44, 13, 27, 55, 12]`, `μ = 2`. -/
def tagV2Vec10 : Fin 8 → Fin 114 := ![12, 38, 107, 42, 7, 26, 55, 10]
def tagV2Vec10Tags : Fin 4 → Fin 114 := ![11, 31, 71, 33]

theorem tagV2Vec10_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec10 tagV2Vec10Tags).map (fun r => List.ofFn r.1)
      = some [14, 41, 107, 44, 13, 27, 55, 12] := by decide +kernel

theorem tagV2Vec10_count :
    tagV2ArrangementCount 114 (univ.image tagV2Vec10) (univ.image tagV2Vec10Tags) = 2 := by
  have p1 : IsTagV2Arrangement 114 (univ.image tagV2Vec10) (univ.image tagV2Vec10Tags)
      ![12, 38, 107, 42, 7, 26, 55, 10] ![11, 31, 71, 33] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p2 : IsTagV2Arrangement 114 (univ.image tagV2Vec10) (univ.image tagV2Vec10Tags)
      ![55, 26, 42, 12, 7, 107, 38, 10] ![11, 71, 31, 33] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagV2ArrangementCount_eq_of_search [12, 38, 107, 42, 7, 26, 55, 10] [11, 31, 71, 33]
    [(![12, 38, 107, 42, 7, 26, 55, 10], ![11, 31, 71, 33]),
     (![55, 26, 42, 12, 7, 107, 38, 10], ![11, 71, 31, 33])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

/-- Vector 11: `tags = [37, 28, 18, 12]`, `w = [36, 46, 15, 32, 36, 29, 55, 13]`, `μ = 2`,
`has_private = false`. -/
def tagV2Vec11 : Fin 8 → Fin 114 := ![34, 43, 11, 27, 30, 26, 56, 10]
def tagV2Vec11Tags : Fin 4 → Fin 114 := ![37, 28, 18, 12]

theorem tagV2Vec11_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec11 tagV2Vec11Tags).map (fun r => List.ofFn r.1)
      = some [36, 46, 15, 32, 36, 29, 55, 13] := by decide +kernel

theorem tagV2Vec11_no_priv :
    ¬ hasPrivate 73 (univ.image tagV2Vec11) (univ.image tagV2Vec11Tags) := by decide +kernel

theorem tagV2Vec11_count :
    tagV2ArrangementCount 114 (univ.image tagV2Vec11) (univ.image tagV2Vec11Tags) = 2 := by
  have p1 : IsTagV2Arrangement 114 (univ.image tagV2Vec11) (univ.image tagV2Vec11Tags)
      ![34, 43, 11, 27, 30, 26, 56, 10] ![37, 28, 18, 12] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p2 : IsTagV2Arrangement 114 (univ.image tagV2Vec11) (univ.image tagV2Vec11Tags)
      ![34, 43, 10, 26, 30, 27, 56, 11] ![37, 28, 18, 12] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagV2ArrangementCount_eq_of_search [34, 43, 11, 27, 30, 26, 56, 10] [37, 28, 18, 12]
    [(![34, 43, 11, 27, 30, 26, 56, 10], ![37, 28, 18, 12]),
     (![34, 43, 10, 26, 30, 27, 56, 11], ![37, 28, 18, 12])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

/-- Vector 12: `tags = [57, 0, 38, 64]`, `w = [20, 75, 62, 98, 58, 48, 50, 16]`, `μ = 1`. -/
def tagV2Vec12 : Fin 8 → Fin 114 := ![18, 72, 60, 96, 53, 45, 46, 13]
def tagV2Vec12Tags : Fin 4 → Fin 114 := ![57, 0, 38, 64]

theorem tagV2Vec12_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec12 tagV2Vec12Tags).map (fun r => List.ofFn r.1)
      = some [20, 75, 62, 98, 58, 48, 50, 16] := by decide +kernel

theorem tagV2Vec12_accepts : TagV2Accepts 114 tagV2Vec12 tagV2Vec12Tags := by decide +kernel

theorem tagV2Vec12_count :
    tagV2ArrangementCount 114 (univ.image tagV2Vec12) (univ.image tagV2Vec12Tags) = 1 :=
  tagV2ArrangementCount_eq_of_search [18, 72, 60, 96, 53, 45, 46, 13] [57, 0, 38, 64]
    [(tagV2Vec12, tagV2Vec12Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTagV2Arrangement_self tagV2Vec12_accepts) (by decide +kernel)

/-- Vector 13 (selected, `μ = 5`, where Rust `arrangements_cap2` saturates at `2`):
`tags = [66, 16, 0, 13]`, `w = [108, 96, 100, 101, 68, 96, 78, 59]`. -/
def tagV2Vec13 : Fin 8 → Fin 114 := ![107, 93, 99, 98, 62, 96, 75, 56]
def tagV2Vec13Tags : Fin 4 → Fin 114 := ![66, 16, 0, 13]

theorem tagV2Vec13_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec13 tagV2Vec13Tags).map (fun r => List.ofFn r.1)
      = some [108, 96, 100, 101, 68, 96, 78, 59] := by decide +kernel

theorem tagV2Vec13_count :
    tagV2ArrangementCount 114 (univ.image tagV2Vec13) (univ.image tagV2Vec13Tags) = 5 := by
  have p1 : IsTagV2Arrangement 114 (univ.image tagV2Vec13) (univ.image tagV2Vec13Tags)
      ![96, 107, 99, 98, 62, 56, 75, 93] ![66, 16, 0, 13] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p2 : IsTagV2Arrangement 114 (univ.image tagV2Vec13) (univ.image tagV2Vec13Tags)
      ![96, 107, 93, 75, 62, 98, 99, 56] ![66, 0, 16, 13] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p3 : IsTagV2Arrangement 114 (univ.image tagV2Vec13) (univ.image tagV2Vec13Tags)
      ![107, 93, 99, 98, 62, 96, 75, 56] ![66, 16, 0, 13] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p4 : IsTagV2Arrangement 114 (univ.image tagV2Vec13) (univ.image tagV2Vec13Tags)
      ![107, 93, 99, 98, 62, 56, 75, 96] ![66, 16, 0, 13] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p5 : IsTagV2Arrangement 114 (univ.image tagV2Vec13) (univ.image tagV2Vec13Tags)
      ![107, 93, 99, 96, 62, 56, 75, 98] ![66, 16, 0, 13] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagV2ArrangementCount_eq_of_search [107, 93, 99, 98, 62, 96, 75, 56] [66, 16, 0, 13]
    [(![96, 107, 99, 98, 62, 56, 75, 93], ![66, 16, 0, 13]),
     (![96, 107, 93, 75, 62, 98, 99, 56], ![66, 0, 16, 13]),
     (![107, 93, 99, 98, 62, 96, 75, 56], ![66, 16, 0, 13]),
     (![107, 93, 99, 98, 62, 56, 75, 96], ![66, 16, 0, 13]),
     (![107, 93, 99, 96, 62, 56, 75, 98], ![66, 16, 0, 13])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Vector 14 (all-shared openings AND all-shared tags): `μ = 1`, rejected by `hasPrivate`. -/
def tagV2Vec14 : Fin 8 → Fin 114 := ![35, 15, 64, 61, 23, 59, 38, 9]
def tagV2Vec14Tags : Fin 4 → Fin 114 := ![27, 19, 0, 22]

theorem tagV2Vec14_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec14 tagV2Vec14Tags).map (fun r => List.ofFn r.1)
      = some [36, 18, 64, 63, 28, 58, 39, 12] := by decide +kernel

theorem tagV2Vec14_accepts : TagV2Accepts 114 tagV2Vec14 tagV2Vec14Tags := by decide +kernel

theorem tagV2Vec14_all_shared :
    ¬ hasPrivate 73 (univ.image tagV2Vec14) (univ.image tagV2Vec14Tags)
    ∧ tagV2ArrangementCount 114 (univ.image tagV2Vec14) (univ.image tagV2Vec14Tags) = 1 :=
  ⟨by decide +kernel,
   tagV2ArrangementCount_eq_of_search [35, 15, 64, 61, 23, 59, 38, 9] [27, 19, 0, 22]
     [(tagV2Vec14, tagV2Vec14Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
     (by simpa using isTagV2Arrangement_self tagV2Vec14_accepts) (by decide +kernel)⟩

/-- Vector 15 (all-shared openings + private tag `84 ≥ 73`): `μ = 1`, accepted by `hasPrivate`,
canonical on Bank 0 (`true`) only and rejected on Bank 1 (`false`). -/
def tagV2Vec15 : Fin 8 → Fin 114 := ![0, 72, 46, 66, 15, 24, 57, 50]
def tagV2Vec15Tags : Fin 4 → Fin 114 := ![19, 35, 23, 84]

theorem tagV2Vec15_run :
    (tagV2PoolRun (List.finRange 114) tagV2Vec15 tagV2Vec15Tags).map (fun r => List.ofFn r.1)
      = some [2, 75, 48, 69, 20, 25, 58, 48] := by decide +kernel

theorem tagV2Vec15_accepts : TagV2Accepts 114 tagV2Vec15 tagV2Vec15Tags := by decide +kernel

theorem tagV2Vec15_priv_and_canonical :
    ¬ hasPrivateOpening 73 (univ.image tagV2Vec15)
    ∧ hasPrivateTag 73 (univ.image tagV2Vec15Tags)
    ∧ hasPrivate 73 (univ.image tagV2Vec15) (univ.image tagV2Vec15Tags)
    ∧ branchIsCanonical 73 (univ.image tagV2Vec15) true
    ∧ ¬ branchIsCanonical 73 (univ.image tagV2Vec15) false
    ∧ tagV2ArrangementCount 114 (univ.image tagV2Vec15) (univ.image tagV2Vec15Tags) = 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   tagV2ArrangementCount_eq_of_search [0, 72, 46, 66, 15, 24, 57, 50] [19, 35, 23, 84]
     [(tagV2Vec15, tagV2Vec15Tags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
     (by simpa using isTagV2Arrangement_self tagV2Vec15_accepts) (by decide +kernel)⟩

end CrossCheck


/-! ### Forgery bound and secp256k1 targets for `tags-80-v2` and `tags-88-v2` -/

section ForgeryBound

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
variable (C : CurveData q E)

open scoped Classical in
/-- **Chained-digest forgery bound for `Opt2212f`.** With `μ = tagV2ArrangementCount N G Tg`,
the accepted digest vectors out of `q^9` number at most
`μ (∏ 4 L_i) q + ∑_i (8)_{i+1} (∏_{j<i} 4 L_j) (excCount (D i)) q^(7 - i)`. -/
theorem relaxed_alpha_tagV2 (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} (D : Fin 8 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 4 → Fin N, IsTagV2Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ tagV2ArrangementCount N G Tg * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin 8, Nat.descFactorial 8 ((i : ℕ) + 1)
            * (∏ j : Fin 8, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (8 - 1 - (i : ℕ)) := by
  rw [← tagV2OrderCount_eq]
  by_cases hG : G.card = 8
  · have h1 := relaxed_alpha_assign C hq hfr hneg D hL s y0 y1 G
      (univ.filter fun f : Fin 8 → Fin N => ∃ g, IsTagV2Arrangement N G Tg f g)
      (fun f hf => by
        obtain ⟨g, hinj, himg, -⟩ := (mem_filter.mp hf).2
        exact ⟨hinj, fun i => himg ▸ mem_image_of_mem _ (mem_univ i)⟩)
    rw [hG] at h1
    refine le_trans (card_le_card ?_) h1
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨f, g, hf, hacc⟩ := hz.2
    exact ⟨mem_univ _, f, mem_filter.mpr ⟨mem_univ _, g, hf⟩, hacc⟩
  · have hempty : (univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 4 → Fin N, IsTagV2Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun z _ => ?_
      rintro ⟨f, g, ⟨hinj, himg, -⟩, -⟩
      exact hG (by rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
    rw [hempty, card_empty]
    exact Nat.zero_le _

open scoped Classical in
/-- Probability form of `relaxed_alpha_tagV2`. -/
theorem relaxed_alpha_tagV2_prob (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} (D : Fin 8 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    ((univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 4 → Fin N, IsTagV2Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℚ)
        / (q : ℚ) ^ 9
      ≤ tagV2ArrangementCount N G Tg * ∏ i, pD C (D i)
        + ∑ i : Fin 8, (Nat.descFactorial 8 ((i : ℕ) + 1) : ℚ)
            * (∏ j : Fin 8, if j < i then pD C (D j) else 1) * DeltaD C (D i) := by
  rw [← arranged_count_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast relaxed_alpha_tagV2 C hq hfr hneg D hL s y0 y1 G Tg) (by positivity)

end ForgeryBound

set_option maxRecDepth 100000 in
/-- **80.00-bit forgery target for `tags-80-v2`** (`tagsV2D80Sorted = [57,58,59,59,59,59,59,59]`,
`μ = 1`): `2^(-80.000) < α-bound < 2^(-79.999)`. Peeling the tightest gates `(57, 58)` first keeps
the exceptional term `arrExc` 15 bits below `2^(-80)`. -/
theorem tagsV2_target_80 :
    arrNum 1 tagsV2D80Sorted ^ 1000 * 2 ^ 79999 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < arrNum 1 tagsV2D80Sorted ^ 1000 * 2 ^ 80000 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **87.989-bit forgery target for `tags-88-v2`** (`tagsV2D88Sorted = [57,58,58,59,59,59,59,59]`,
`μ = 1`): main term `2^(-88.000)` plus exceptional term `≈ 2^(-95.097)` (from the `d = 57`
tightest gate) gives `α ≈ 2^(-87.9895)`, certified as `2^(-87.990) < α-bound < 2^(-87.989)`. -/
theorem tagsV2_target_88 :
    arrNum 1 tagsV2D88Sorted ^ 1000 * 2 ^ 87989 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < arrNum 1 tagsV2D88Sorted ^ 1000 * 2 ^ 87990 := by decide +kernel

section Model

variable [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]

open scoped Classical in
/-- secp256k1 forgery bound for the `Opt2212f` lock. -/
theorem tagV2_secp (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {N : ℕ} (D : Fin 8 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 4 → Fin N, IsTagV2Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ arrNum (tagV2ArrangementCount N G Tg) D := by
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < secpQ := by
    intro i
    rw [hr, derLen_secpR, he]; exact two_Lmax_lt_secpQ (hD i)
  have hfr := C.fiber_r secpQ_ne_two (by rw [hc, hr]; exact secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, neg_r_val C hr]; exact secpR_ge.2
  have h := relaxed_alpha_tagV2 C secpQ_ne_two hfr hneg D hL s y0 y1 G Tg
  simp only [hr, derLen_secpR, he, excCount_secp C hr hc] at h
  exact h

open scoped Classical in
theorem tagV2_forgery_lt (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {N : ℕ} (D : Fin 8 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin N))
    (A : ℕ) (hA : tagV2ArrangementCount N G Tg ≤ A) (k e : ℕ)
    (hnum : arrNum A D ^ k * 2 ^ e < (secpQ ^ 9) ^ k) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 4 → Fin N, IsTagV2Arrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ k * 2 ^ e < 1 := by
  have hb : 0 < secpQ ^ 9 := pow_pos secpQ_pos _
  have e' : ((secpQ ^ 9 : ℕ) : ℚ) = (secpQ : ℚ) ^ 9 := by push_cast; rfl
  rw [← e']
  refine ratio_pow_lt_one hb (lt_of_le_of_lt ?_ hnum)
  have h1 := tagV2_secp C hr hc D hD s y0 y1 G Tg
  have h2 : arrNum (tagV2ArrangementCount N G Tg) D ≤ arrNum A D := by
    unfold arrNum arrMain
    gcongr
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h1.trans h2) k)

open scoped Classical in
/-- **80 bits (`tags-80-v2`):** any `μ = 1` disclosure of the 114-commitment bank at
`tagsV2D80Sorted = [57, 58, 59, 59, 59, 59, 59, 59]` has per-trial forgery probability
`α < 2^(-79.999)`. -/
theorem tagsV2_forgery_80 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 114 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 114))
    (hA : tagV2ArrangementCount 114 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 114, ∃ g : Fin 4 → Fin 114, IsTagV2Arrangement 114 G Tg f g ∧
          ∀ i, RelaxedAccepts C (tagsV2D80Sorted i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 :=
  tagV2_forgery_lt C hr hc tagsV2D80Sorted (by decide) s y0 y1 G Tg 1 hA 1000 79999
    tagsV2_target_80.1

open scoped Classical in
/-- **88-bit level (`tags-88-v2`):** any `μ = 1` disclosure of the 114-commitment bank at
`tagsV2D88Sorted = [57, 58, 58, 59, 59, 59, 59, 59]` has per-trial forgery probability
`α < 2^(-87.989)`. -/
theorem tagsV2_forgery_88 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 114 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 114))
    (hA : tagV2ArrangementCount 114 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 114, ∃ g : Fin 4 → Fin 114, IsTagV2Arrangement 114 G Tg f g ∧
          ∀ i, RelaxedAccepts C (tagsV2D88Sorted i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 87989 < 1 :=
  tagV2_forgery_lt C hr hc tagsV2D88Sorted (by decide) s y0 y1 G Tg 1 hA 1000 87989
    tagsV2_target_88.1

end Model


/-! ### Packing condition for `N = 114` and raw dual-bank nonce counts -/

/-- The sufficient packing condition `4 N (L + 1) < q` holds for each `N = 114` bank at
`L = L_31` (`D = 59`), with `0.167` to `0.168` bits of room. -/
theorem dualBank114_packing_condition :
    4 * 114 * (Lmax 31 + 1) < secpQ ∧ 4 * 114 * (Lmax 31 + 1) = 4 * 114 * 2 ^ 247
    ∧ (4 * 114 * (Lmax 31 + 1)) ^ 1000 * 2 ^ 167 < secpQ ^ 1000
    ∧ secpQ ^ 1000 < (4 * 114 * (Lmax 31 + 1)) ^ 1000 * 2 ^ 168 := by
  decide +kernel

/-- Exact count of distinct bank-consistent ordered 8-tuples across both banks:
`2 · (114)_8 - (73)_8 = 43,837,370,747,533,440 ≈ 2^55.283`. -/
def dualBank114Tuples : ℕ :=
  2 * Nat.descFactorial 114 8 - Nat.descFactorial 73 8

theorem dualBank114_tuples_value :
    dualBank114Tuples = 43837370747533440
    ∧ 2 ^ 55283 < dualBank114Tuples ^ 1000
    ∧ dualBank114Tuples ^ 1000 < 2 ^ 55284 := by decide +kernel

/-- `(2 · (114)_8 - (73)_8) ∏_i a_i`, times `q^8`, before the empirical schedule/arrangement
filter `p_tot`. -/
def dualBank114RawThetaNum (D : Fin 8 → ℕ) : ℕ :=
  dualBank114Tuples * ∏ i, 4 * (Lmax (D i - 28) - Lmax (D i - 29))

set_option maxRecDepth 100000 in
/-- **Raw dual-bank per-challenge probability brackets** before empirical schedule/`μ = 1` filters:
- `tags-80-v2`: `2^(-24.763) < p_raw < 2^(-24.762)` (`≈ 3.51436 × 10⁻⁸`)
- `tags-88-v2`: `2^(-32.763) < p_raw < 2^(-32.762)` (`≈ 1.37280 × 10⁻¹⁰`). -/
theorem dualBank114_raw_nonce_counts :
    (dualBank114RawThetaNum tagsV2D80 ^ 1000 * 2 ^ 24762 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < dualBank114RawThetaNum tagsV2D80 ^ 1000 * 2 ^ 24763)
    ∧ (dualBank114RawThetaNum tagsV2D88 ^ 1000 * 2 ^ 32762 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < dualBank114RawThetaNum tagsV2D88 ^ 1000 * 2 ^ 32763) := by
  decide +kernel


/-! ### Exact combinatorial valid-tuple count for `Opt2212f` and dual-bank `hasPrivate`

For any pool size `M ≥ 16`, `tagV2PoolRunDepth` establishes an exact bijection between
accepted opening 8-tuples `tagV2ValidSet M` and the 5-factor depth space of size
`tagV2ValidCount M`:
- `M = 114`: `12,759 × 106 × 12,063 × 11,235 × 106 = 19,429,282,930,247,820`
- `M = 73`:  `5,133 × 65 × 4,724 × 4,224 × 65 = 432,744,718,348,800`.

Every accepted run on the 73-commitment shared prefix embeds into `Fin 114` with all 8 openings
and all 4 tags in `< 73`, so it is excluded by `hasPrivate 73`. Thus each bank admits at most
`19,429,282,930,247,820 - 432,744,718,348,800 = 18,996,538,211,899,020` `hasPrivate`-valid
8-tuples, and the dual-bank union admits at most `37,993,076,423,798,040` (`86.6682%` of
`dualBank114Tuples`). -/

section ExactValidCounts

private theorem takeAtIdx_exists_of_lt {α : Type*} {pool : List α} {idx : ℤ}
    (h0 : 0 ≤ idx) (hlt : idx.toNat < pool.length) :
    ∃ e rest, takeAtIdx pool idx = some (e, rest) ∧ rest.length + 1 = pool.length := by
  unfold takeAtIdx
  simp only [h0, ↓reduceDIte]
  have hget : pool[idx.toNat]? = some pool[idx.toNat] := List.getElem?_eq_getElem hlt
  rw [hget]
  refine ⟨pool[idx.toNat], pool.eraseIdx idx.toNat, rfl, ?_⟩
  rw [List.length_eraseIdx_of_lt hlt]
  omega

private theorem takeEntry_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {l : List α} {e : α} {j : ℕ} {rest : List α}
    (h : takeEntry l e = some (j, rest)) :
    takeEntry (l.map f) (f e) = some (j, rest.map f) := by
  unfold takeEntry at h ⊢
  split_ifs at h with he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hmem : f e ∈ l.map f := List.mem_map.mpr ⟨e, he, rfl⟩
  simp only [hmem, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · clear h hmem
    induction l with
    | nil => simp at he
    | cons a l ih =>
      by_cases hae : a = e
      · subst hae; simp [List.idxOf_cons_self]
      · have hne : f a ≠ f e := fun h' => hae (hf h')
        have he' : e ∈ l := (List.mem_cons.mp he).resolve_left (Ne.symm hae)
        rw [List.map_cons, List.idxOf_cons_ne _ (by simpa using hne),
          List.idxOf_cons_ne _ (by simpa using hae), ih he']
  · clear h hmem he
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases hae : a = e
      · subst hae; simp [List.erase_cons_head]
      · have hne : f a ≠ f e := fun h' => hae (hf h')
        rw [List.map_cons, List.erase_cons_tail (by simpa using hne),
          List.erase_cons_tail (by simpa using hae), List.map_cons, ih]

private theorem takeEntry_append_left {α : Type*} [DecidableEq α]
    {l1 l2 : List α} {e : α} {j : ℕ} {rest : List α}
    (h : takeEntry l1 e = some (j, rest)) :
    takeEntry (l1 ++ l2) e = some (j, rest ++ l2) := by
  unfold takeEntry at h ⊢
  split_ifs at h with he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hmem : e ∈ l1 ++ l2 := List.mem_append_left l2 he
  simp only [hmem, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, List.erase_append_left l2 he⟩
  clear h hmem
  induction l1 with
  | nil => simp at he
  | cons a l ih =>
    by_cases hae : a = e
    · subst hae; simp [List.idxOf_cons_self]
    · have he' : e ∈ l := (List.mem_cons.mp he).resolve_left (Ne.symm hae)
      rw [List.cons_append, List.idxOf_cons_ne _ (by simpa using hae),
        List.idxOf_cons_ne _ (by simpa using hae), ih he']

/-- Exact combinatorial count of `TagV2Accepts M`-valid opening 8-tuples on a pool of size `M`. -/
def tagV2ValidCount (M : ℕ) : ℕ :=
  absDiffPairCountZero M (M - 1) 2 3 (M - 11) *
  (M - 8) *
  absDiffPairCountPos (M - 3) (M - 4) 4 5 1 (M - 9) *
  absDiffPairCountPos (M - 6) (M - 7) 4 5 2 (M - 7) *
  (M - 8)

/-- Opening 8-tuples on a pool of size `M` accepted by `TagV2Accepts M` for some tag vector. -/
noncomputable def tagV2ValidSet (M : ℕ) : Finset (Fin 8 → Fin M) :=
  (Set.toFinite {es : Fin 8 → Fin M | ∃ ts : Fin 4 → Fin M, TagV2Accepts M es ts}).toFinset

theorem mem_tagV2ValidSet {M : ℕ} {es : Fin 8 → Fin M} :
    es ∈ tagV2ValidSet M ↔ ∃ ts : Fin 4 → Fin M, TagV2Accepts M es ts := by
  simp [tagV2ValidSet]

set_option linter.constructorNameAsVariable false in
open scoped Classical in
/-- **Exact cardinality of `tagV2ValidSet M`** for any pool size `M ≥ 16`:
bijection with the 5-factor depth space of `Opt2212f`. -/
theorem card_tagV2ValidSet_eq (M : ℕ) (hM : 16 ≤ M) :
    (tagV2ValidSet M).card = tagV2ValidCount M := by
  let S01 : Finset (Fin M × Fin (M - 1)) :=
    univ.filter fun p => absDiff (p.2.val + 2) (p.1.val + 3) < M - 11
  let S4 : Finset (Fin (M - 8)) := univ
  let S23 : Finset (Fin (M - 3) × Fin (M - 4)) :=
    univ.filter fun p => 1 ≤ absDiff (p.2.val + 4) (p.1.val + 5) ∧
      absDiff (p.2.val + 4) (p.1.val + 5) < M - 9
  let S56 : Finset (Fin (M - 6) × Fin (M - 7)) :=
    univ.filter fun p => 2 ≤ absDiff (p.2.val + 4) (p.1.val + 5) ∧
      absDiff (p.2.val + 4) (p.1.val + 5) < M - 7
  let S7 : Finset (Fin (M - 8)) := univ
  have hS01 : S01.card = absDiffPairCountZero M (M - 1) 2 3 (M - 11) :=
    card_absDiff_pairs_zero (by omega) (by omega)
  have hS4 : S4.card = M - 8 := by simp [S4]
  have hS23 : S23.card = absDiffPairCountPos (M - 3) (M - 4) 4 5 1 (M - 9) :=
    card_absDiff_pairs_pos (by omega) (by omega) (by omega)
  have hS56 : S56.card = absDiffPairCountPos (M - 6) (M - 7) 4 5 2 (M - 7) :=
    card_absDiff_pairs_pos (by omega) (by omega) (by omega)
  have hS7 : S7.card = M - 8 := by simp [S7]
  let P := S01 ×ˢ S4 ×ˢ S23 ×ˢ S56 ×ˢ S7
  have hP : P.card = tagV2ValidCount M := by
    simp only [P, card_product, hS01, hS4, hS23, hS56, hS7, tagV2ValidCount, mul_assoc]
  rw [← hP]
  let wOf : ((Fin M × Fin (M - 1)) × Fin (M - 8) × (Fin (M - 3) × Fin (M - 4)) ×
      (Fin (M - 6) × Fin (M - 7)) × Fin (M - 8)) → (Fin 8 → ℕ) :=
    fun t => tagV2Numbers ![t.1.2.val, t.1.1.val, t.2.2.1.2.val, t.2.2.1.1.val,
      t.2.1.val, t.2.2.2.1.2.val, t.2.2.2.1.1.val, t.2.2.2.2.val]
  have hrunDepth : ∀ t ∈ P, ∃ es ts rest,
      tagV2PoolRunDepth (List.finRange M) (wOf t) = some (es, ts, rest) := by
    intro t ht
    simp only [P, S01, S4, S23, S56, S7, mem_product, mem_filter, mem_univ, true_and, and_true] at ht
    obtain ⟨h01, ⟨h23lo, h23hi⟩, ⟨h56lo, h56hi⟩⟩ := ht
    have hd : ∀ ℓ : Fin 8, tagV2Depth (wOf t) ℓ =
        ((![t.1.2.val, t.1.1.val, t.2.2.1.2.val, t.2.2.1.1.val,
            t.2.1.val, t.2.2.2.1.2.val, t.2.2.2.1.1.val, t.2.2.2.2.val] ℓ : ℕ) : ℤ) := by
      intro ℓ; simp [wOf, tagV2Depth, tagV2Numbers]
    have hlen : (List.finRange M).length = M := List.length_finRange
    have hj1 := t.1.1.isLt; have hj0 := t.1.2.isLt; have hj4 := t.2.1.isLt
    have hj3 := t.2.2.1.1.isLt; have hj2 := t.2.2.1.2.isLt
    have hj6 := t.2.2.2.1.1.isLt; have hj5 := t.2.2.2.1.2.isLt; have hj7 := t.2.2.2.2.isLt
    obtain ⟨e1, p1, k1, l1⟩ := takeAtIdx_exists_of_lt (pool := List.finRange M)
      (idx := (t.1.1.val : ℤ)) (by omega) (by rw [hlen, Int.toNat_natCast]; omega)
    obtain ⟨e0, p2, k2, l2⟩ := takeAtIdx_exists_of_lt (pool := p1)
      (idx := (t.1.2.val : ℤ)) (by omega) (by rw [Int.toNat_natCast]; omega)
    obtain ⟨e4, p3, k3, l3⟩ := takeAtIdx_exists_of_lt (pool := p2)
      (idx := (t.2.1.val : ℤ)) (by omega) (by rw [Int.toNat_natCast]; omega)
    obtain ⟨e3, p4, k4, l4⟩ := takeAtIdx_exists_of_lt (pool := p3)
      (idx := (t.2.2.1.1.val : ℤ)) (by omega) (by rw [Int.toNat_natCast]; omega)
    obtain ⟨e2, p5, k5, l5⟩ := takeAtIdx_exists_of_lt (pool := p4)
      (idx := (t.2.2.1.2.val : ℤ)) (by omega) (by rw [Int.toNat_natCast]; omega)
    have hc0 : tagV2Join0 (wOf t) = ((t.2.1.val + 3 : ℕ) : ℤ) := by
      simp [tagV2Join0, wOf, tagV2Numbers, tagV2Above]; omega
    obtain ⟨t0, p6, k6, l6⟩ := takeAtIdx_exists_of_lt (pool := p5)
      (idx := tagV2Join0 (wOf t)) (by rw [hc0]; omega)
      (by rw [hc0, Int.toNat_natCast]; omega)
    obtain ⟨e6, p7, k7, l7⟩ := takeAtIdx_exists_of_lt (pool := p6)
      (idx := (t.2.2.2.1.1.val : ℤ)) (by omega) (by rw [Int.toNat_natCast]; omega)
    obtain ⟨e5, p8, k8, l8⟩ := takeAtIdx_exists_of_lt (pool := p7)
      (idx := (t.2.2.2.1.2.val : ℤ)) (by omega) (by rw [Int.toNat_natCast]; omega)
    obtain ⟨e7, p9, k9, l9⟩ := takeAtIdx_exists_of_lt (pool := p8)
      (idx := (t.2.2.2.2.val : ℤ)) (by omega) (by rw [Int.toNat_natCast]; omega)
    have hc1 : tagV2Join1 (wOf t) = ((absDiff (t.2.2.2.1.2.val + 4) (t.2.2.2.1.1.val + 5) - 2 : ℕ) : ℤ) := by
      simp only [tagV2Join1, wOf, tagV2Numbers, tagV2Above, Matrix.cons_val]
      rw [natAbs_sub_eq_absDiff]; omega
    obtain ⟨t1, p10, k10, l10⟩ := takeAtIdx_exists_of_lt (pool := p9)
      (idx := tagV2Join1 (wOf t)) (by rw [hc1]; omega)
      (by rw [hc1, Int.toNat_natCast]; omega)
    have hc2 : tagV2Join2 (wOf t) = ((absDiff (t.2.2.1.2.val + 4) (t.2.2.1.1.val + 5) - 1 : ℕ) : ℤ) := by
      simp only [tagV2Join2, wOf, tagV2Numbers, tagV2Above, Matrix.cons_val]
      rw [natAbs_sub_eq_absDiff]; omega
    obtain ⟨t2, p11, k11, l11⟩ := takeAtIdx_exists_of_lt (pool := p10)
      (idx := tagV2Join2 (wOf t)) (by rw [hc2]; omega)
      (by rw [hc2, Int.toNat_natCast]; omega)
    have hc3 : tagV2Join3 (wOf t) = ((absDiff (t.1.2.val + 2) (t.1.1.val + 3) : ℕ) : ℤ) := by
      simp only [tagV2Join3, wOf, tagV2Numbers, tagV2Above, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [natAbs_sub_eq_absDiff]
    obtain ⟨t3, p12, k12, -⟩ := takeAtIdx_exists_of_lt (pool := p11)
      (idx := tagV2Join3 (wOf t)) (by rw [hc3]; omega)
      (by rw [hc3, Int.toNat_natCast]; omega)
    refine ⟨![e0, e1, e2, e3, e4, e5, e6, e7], ![t0, t1, t2, t3], p12, ?_⟩
    unfold tagV2PoolRunDepth
    rw [hd 1]; change (takeAtIdx _ (t.1.1.val : ℤ)).bind _ = _
    rw [k1, Option.bind_some, hd 0]; change (takeAtIdx _ (t.1.2.val : ℤ)).bind _ = _
    rw [k2, Option.bind_some, hd 4]; change (takeAtIdx _ (t.2.1.val : ℤ)).bind _ = _
    rw [k3, Option.bind_some, hd 3]; change (takeAtIdx _ (t.2.2.1.1.val : ℤ)).bind _ = _
    rw [k4, Option.bind_some, hd 2]; change (takeAtIdx _ (t.2.2.1.2.val : ℤ)).bind _ = _
    rw [k5, Option.bind_some, k6, Option.bind_some, hd 6]
    change (takeAtIdx _ (t.2.2.2.1.1.val : ℤ)).bind _ = _
    rw [k7, Option.bind_some, hd 5]; change (takeAtIdx _ (t.2.2.2.1.2.val : ℤ)).bind _ = _
    rw [k8, Option.bind_some, hd 7]; change (takeAtIdx _ (t.2.2.2.2.val : ℤ)).bind _ = _
    rw [k9, Option.bind_some, k10, Option.bind_some, k11, Option.bind_some, k12, Option.map_some]
  symm
  refine Finset.card_bij
    (fun t ht => (hrunDepth t ht).choose)
    ?_ ?_ ?_
  · intro t ht
    obtain ⟨ts, rest, hdepth⟩ := (hrunDepth t ht).choose_spec
    have hrun := tagV2PoolRun_of_depth (List.nodup_finRange M) hdepth
    exact mem_tagV2ValidSet.mpr ⟨ts, tagV2Accepts_iff.mpr ⟨wOf t, rest, hrun⟩⟩
  · intro t1 ht1 t2 ht2 hes
    obtain ⟨ts1, rest1, hd1⟩ := (hrunDepth t1 ht1).choose_spec
    obtain ⟨ts2, rest2, hd2⟩ := (hrunDepth t2 ht2).choose_spec
    have hr1 := tagV2PoolRun_of_depth (List.nodup_finRange M) hd1
    have hr2 := tagV2PoolRun_of_depth (List.nodup_finRange M) hd2
    rw [hes] at hr1
    have hw : wOf t1 = wOf t2 := (tagV2PoolRun_tags_unique hr1 hr2).2.1
    have hval : ∀ ℓ : Fin 8, wOf t1 ℓ = wOf t2 ℓ := fun ℓ => congrFun hw ℓ
    rcases t1 with ⟨⟨a1, a0⟩, a4, ⟨a3, a2⟩, ⟨a6, a5⟩, a7⟩
    rcases t2 with ⟨⟨b1, b0⟩, b4, ⟨b3, b2⟩, ⟨b6, b5⟩, b7⟩
    have e0 : a0.val + tagV2Above 0 = b0.val + tagV2Above 0 := hval 0
    have e1 : a1.val + tagV2Above 1 = b1.val + tagV2Above 1 := hval 1
    have e2 : a2.val + tagV2Above 2 = b2.val + tagV2Above 2 := hval 2
    have e3 : a3.val + tagV2Above 3 = b3.val + tagV2Above 3 := hval 3
    have e4 : a4.val + tagV2Above 4 = b4.val + tagV2Above 4 := hval 4
    have e5 : a5.val + tagV2Above 5 = b5.val + tagV2Above 5 := hval 5
    have e6 : a6.val + tagV2Above 6 = b6.val + tagV2Above 6 := hval 6
    have e7 : a7.val + tagV2Above 7 = b7.val + tagV2Above 7 := hval 7
    have h0 : a0 = b0 := Fin.ext (by omega)
    have h1 : a1 = b1 := Fin.ext (by omega)
    have h2 : a2 = b2 := Fin.ext (by omega)
    have h3 : a3 = b3 := Fin.ext (by omega)
    have h4 : a4 = b4 := Fin.ext (by omega)
    have h5 : a5 = b5 := Fin.ext (by omega)
    have h6 : a6 = b6 := Fin.ext (by omega)
    have h7 : a7 = b7 := Fin.ext (by omega)
    subst h0 h1 h2 h3 h4 h5 h6 h7
    rfl
  · intro es hes
    obtain ⟨ts, hacc⟩ := mem_tagV2ValidSet.mp hes
    obtain ⟨w, rest, hrun⟩ := tagV2Accepts_iff.mp hacc
    have hdepth := tagV2PoolRunDepth_of_tagV2PoolRun hrun
    obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j6, p7, j5, p8, j7, p9,
      rt1, p10, rt2, p11, rt3,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, c0, c1, c2, c3⟩ :=
      tagV2PoolRun_eq_some_iff.mp hrun
    have l0 : (List.finRange M).length = M := List.length_finRange
    have := takeEntry_lt h1; have := takeEntry_lt h2; have := takeEntry_lt h3
    have := takeEntry_lt h4; have := takeEntry_lt h5; have := takeEntry_lt h6
    have := takeEntry_lt h7; have := takeEntry_lt h8; have := takeEntry_lt h9
    have := takeEntry_lt h10; have := takeEntry_lt h11; have := takeEntry_lt h12
    simp only [tagV2Join0, tagV2Join1, tagV2Join2, tagV2Join3, tagV2Numbers, tagV2Above,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2 c3
    rw [natAbs_sub_eq_absDiff] at c1 c2 c3
    let t : (Fin M × Fin (M - 1)) × Fin (M - 8) × (Fin (M - 3) × Fin (M - 4)) ×
        (Fin (M - 6) × Fin (M - 7)) × Fin (M - 8) :=
      ((⟨j1, by omega⟩, ⟨j0, by omega⟩), ⟨j4, by omega⟩,
       (⟨j3, by omega⟩, ⟨j2, by omega⟩),
       (⟨j6, by omega⟩, ⟨j5, by omega⟩),
       ⟨j7, by omega⟩)
    have ht : t ∈ P := by
      simp only [t, P, S01, S4, S23, S56, S7, mem_product, mem_filter, mem_univ, true_and, and_true]
      exact ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    refine ⟨t, ht, ?_⟩
    obtain ⟨ts', rest', hd'⟩ := (hrunDepth t ht).choose_spec
    have hw : wOf t = tagV2Numbers ![j0, j1, j2, j3, j4, j5, j6, j7] := rfl
    have heq : some ((hrunDepth t ht).choose, ts', rest') = some (es, ts, rest) := by
      rw [← hd', hw, hdepth]
    exact (Prod.mk.inj (Option.some.inj heq)).1

/-- Embedding the 73-commitment shared prefix into the 114-commitment bank pool. -/
def sharedEmbed114 : Fin 73 → Fin 114 := Fin.castLE (by omega)

theorem sharedEmbed114_injective : Function.Injective sharedEmbed114 :=
  Fin.castLE_injective (by omega)

private theorem finRange_114_eq_append :
    List.finRange 114 = (List.finRange 73).map sharedEmbed114 ++
      (List.finRange 41).map (fun i : Fin 41 => ⟨73 + i.val, by omega⟩) := by
  decide +kernel

/-- Every accepted `Opt2212f` run on the 73-commitment shared prefix embeds into an accepted
all-shared run on the 114-commitment bank pool. -/
theorem tagV2Accepts_114_of_73 {es : Fin 8 → Fin 73} {ts : Fin 4 → Fin 73}
    (h : TagV2Accepts 73 es ts) :
    TagV2Accepts 114 (sharedEmbed114 ∘ es) (sharedEmbed114 ∘ ts) := by
  obtain ⟨w, rest, hrun⟩ := tagV2Accepts_iff.mp h
  obtain ⟨j1, p1, j0, p2, j4, p3, j3, p4, j2, p5, rt0, p6, j6, p7, j5, p8, j7, p9,
    rt1, p10, rt2, p11, rt3,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, c0, c1, c2, c3⟩ :=
    tagV2PoolRun_eq_some_iff.mp hrun
  set suf : List (Fin 114) := (List.finRange 41).map (fun i : Fin 41 => ⟨73 + i.val, by omega⟩)
  have step := fun {l : List (Fin 73)} {e : Fin 73} {j : ℕ} {r : List (Fin 73)}
      (hk : takeEntry l e = some (j, r)) =>
    takeEntry_append_left (l2 := suf) (takeEntry_map_injective sharedEmbed114_injective hk)
  refine tagV2Accepts_iff.mpr ⟨tagV2Numbers ![j0, j1, j2, j3, j4, j5, j6, j7],
    rest.map sharedEmbed114 ++ suf, ?_⟩
  rw [finRange_114_eq_append]
  exact tagV2PoolRun_eq_some_iff.mpr ⟨j1, p1.map sharedEmbed114 ++ suf,
    j0, p2.map sharedEmbed114 ++ suf, j4, p3.map sharedEmbed114 ++ suf,
    j3, p4.map sharedEmbed114 ++ suf, j2, p5.map sharedEmbed114 ++ suf,
    rt0, p6.map sharedEmbed114 ++ suf, j6, p7.map sharedEmbed114 ++ suf,
    j5, p8.map sharedEmbed114 ++ suf, j7, p9.map sharedEmbed114 ++ suf,
    rt1, p10.map sharedEmbed114 ++ suf, rt2, p11.map sharedEmbed114 ++ suf, rt3,
    step h1, step h2, step h3, step h4, step h5, step h6, step h7, step h8,
    step h9, step h10, step h11, step h12, rfl, c0, c1, c2, c3⟩

/-- Single-bank valid opening 8-tuples that also satisfy `hasPrivate 73` (at least one opening
or tag in the 41 private slots `73..113`). -/
noncomputable def tagV2ValidPrivSet : Finset (Fin 8 → Fin 114) :=
  (Set.toFinite {es : Fin 8 → Fin 114 | ∃ ts : Fin 4 → Fin 114,
    TagV2Accepts 114 es ts ∧ hasPrivate 73 (univ.image es) (univ.image ts)}).toFinset

theorem mem_tagV2ValidPrivSet {es : Fin 8 → Fin 114} :
    es ∈ tagV2ValidPrivSet ↔ ∃ ts : Fin 4 → Fin 114,
      TagV2Accepts 114 es ts ∧ hasPrivate 73 (univ.image es) (univ.image ts) := by
  simp [tagV2ValidPrivSet]

open scoped Classical in
/-- Exact combinatorial bound on single-bank `hasPrivate`-valid 8-tuples:
`tagV2ValidCount 114 - tagV2ValidCount 73 = 18,996,538,211,899,020`. -/
theorem card_tagV2ValidPrivSet_le :
    tagV2ValidPrivSet.card ≤ tagV2ValidCount 114 - tagV2ValidCount 73 := by
  let S_sh := (tagV2ValidSet 73).image (fun es : Fin 8 → Fin 73 => sharedEmbed114 ∘ es)
  have hsub1 : tagV2ValidPrivSet ⊆ tagV2ValidSet 114 := by
    intro es hes
    obtain ⟨ts, hacc, -⟩ := mem_tagV2ValidPrivSet.mp hes
    exact mem_tagV2ValidSet.mpr ⟨ts, hacc⟩
  have hsub2 : S_sh ⊆ tagV2ValidSet 114 := by
    intro es hes
    obtain ⟨es0, hes0, rfl⟩ := mem_image.mp hes
    obtain ⟨ts0, hacc0⟩ := mem_tagV2ValidSet.mp hes0
    exact mem_tagV2ValidSet.mpr ⟨sharedEmbed114 ∘ ts0, tagV2Accepts_114_of_73 hacc0⟩
  have hdisj : Disjoint tagV2ValidPrivSet S_sh := by
    rw [disjoint_left]
    intro es h1 h2
    obtain ⟨ts, hacc, hpriv⟩ := mem_tagV2ValidPrivSet.mp h1
    obtain ⟨es0, hes0, rfl⟩ := mem_image.mp h2
    obtain ⟨ts0, hacc0⟩ := mem_tagV2ValidSet.mp hes0
    have hts : ts = sharedEmbed114 ∘ ts0 :=
      tagV2Accepts_tags_unique hacc (tagV2Accepts_114_of_73 hacc0)
    subst hts
    rcases hpriv with ⟨x, hx, hge⟩ | ⟨x, hx, hge⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      simp only [Function.comp_apply, sharedEmbed114, Fin.val_castLE] at hge
      exact absurd (es0 i).isLt (by omega)
    · obtain ⟨k, -, rfl⟩ := mem_image.mp hx
      simp only [Function.comp_apply, sharedEmbed114, Fin.val_castLE] at hge
      exact absurd (ts0 k).isLt (by omega)
  have hinj : Function.Injective (fun es : Fin 8 → Fin 73 => sharedEmbed114 ∘ es) := by
    intro a b hab
    funext i
    exact sharedEmbed114_injective (congrFun hab i)
  have hcard_sh : S_sh.card = tagV2ValidCount 73 := by
    rw [card_image_of_injective _ hinj, card_tagV2ValidSet_eq 73 (by omega)]
  have hle : tagV2ValidPrivSet.card + S_sh.card ≤ (tagV2ValidSet 114).card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hsub1 hsub2)
  rw [hcard_sh, card_tagV2ValidSet_eq 114 (by omega)] at hle
  omega

/-- Exact combinatorial dual-bank valid-tuple bound excluding all-shared tuples (`valid_73`):
`2 · (19,429,282,930,247,820 - 432,744,718,348,800) = 37,993,076,423,798,040`
(`86.6682%` of `dualBank114Tuples = 43,837,370,747,533,440`). -/
def dualBank114ValidTuples : ℕ :=
  2 * (tagV2ValidCount 114 - tagV2ValidCount 73)

/-- Kernel-checked exact values of `tagV2ValidCount 114`, `tagV2ValidCount 73`, and
`dualBank114ValidTuples ≤ dualBank114Tuples`. -/
theorem dualBank114ValidTuples_value :
    tagV2ValidCount 114 = 19429282930247820
    ∧ tagV2ValidCount 73 = 432744718348800
    ∧ dualBank114ValidTuples = 37993076423798040
    ∧ dualBank114ValidTuples ≤ dualBank114Tuples := by decide +kernel

open scoped Classical in
/-- Dual-bank global valid opening 8-tuples (on Bank 0 or Bank 1) satisfying `hasPrivate 73`. -/
noncomputable def dualBank114ValidSet : Finset (Fin 8 → BankEntry 73 41) :=
  (tagV2ValidPrivSet.image (fun es : Fin 8 → Fin 114 =>
      bankEmbed (nShared := 73) (kPriv := 41) true ∘ es)) ∪
  (tagV2ValidPrivSet.image (fun es : Fin 8 → Fin 114 =>
      bankEmbed (nShared := 73) (kPriv := 41) false ∘ es))

open scoped Classical in
theorem mem_dualBank114ValidSet_of_bank {b : Bool} {es : Fin 8 → Fin 114} {ts : Fin 4 → Fin 114}
    (hacc : TagV2Accepts 114 es ts)
    (hpriv : hasPrivate 73 (univ.image es) (univ.image ts)) :
    (bankEmbed (nShared := 73) (kPriv := 41) b ∘ es) ∈ dualBank114ValidSet := by
  unfold dualBank114ValidSet
  rw [mem_union]
  have hmem : es ∈ tagV2ValidPrivSet := mem_tagV2ValidPrivSet.mpr ⟨ts, hacc, hpriv⟩
  cases b
  · exact Or.inr (mem_image_of_mem _ hmem)
  · exact Or.inl (mem_image_of_mem _ hmem)

open scoped Classical in
/-- **Exact combinatorial bound on `dualBank114ValidSet`:** at most `37,993,076,423,798,040`
(`86.6682%` of `dualBank114Tuples`). -/
theorem card_dualBank114ValidSet_le : dualBank114ValidSet.card ≤ dualBank114ValidTuples := by
  unfold dualBank114ValidSet dualBank114ValidTuples
  let f0 : (Fin 8 → Fin 114) → (Fin 8 → BankEntry 73 41) :=
    fun es => bankEmbed (nShared := 73) (kPriv := 41) true ∘ es
  let f1 : (Fin 8 → Fin 114) → (Fin 8 → BankEntry 73 41) :=
    fun es => bankEmbed (nShared := 73) (kPriv := 41) false ∘ es
  calc (tagV2ValidPrivSet.image f0 ∪ tagV2ValidPrivSet.image f1).card
      ≤ (tagV2ValidPrivSet.image f0).card + (tagV2ValidPrivSet.image f1).card := card_union_le _ _
    _ ≤ tagV2ValidPrivSet.card + tagV2ValidPrivSet.card :=
        Nat.add_le_add card_image_le card_image_le
    _ = 2 * tagV2ValidPrivSet.card := by omega
    _ ≤ 2 * (tagV2ValidCount 114 - tagV2ValidCount 73) :=
        Nat.mul_le_mul_left 2 card_tagV2ValidPrivSet_le

/-- Exact valid-tuple dual-bank nonce numerator `dualBank114ValidTuples · ∏_i a_i` (times `q^8`),
tightening `dualBank114RawThetaNum` by the exact combinatorial factor `86.6682%`. -/
def dualBank114ValidThetaNum (D : Fin 8 → ℕ) : ℕ :=
  dualBank114ValidTuples * ∏ i, 4 * (Lmax (D i - 28) - Lmax (D i - 29))

theorem dualBank114ValidThetaNum_le_raw (D : Fin 8 → ℕ) :
    dualBank114ValidThetaNum D ≤ dualBank114RawThetaNum D := by
  unfold dualBank114ValidThetaNum dualBank114RawThetaNum
  exact Nat.mul_le_mul_right _ dualBank114ValidTuples_value.2.2.2

set_option maxRecDepth 100000 in
/-- **Exact combinatorial valid-tuple per-challenge probability bracket for `tags-80-v2`:**
`2^(-24.969) < p_valid < 2^(-24.968)` (`≈ 3.04584 × 10⁻⁸`, `0.206` bits below raw `2^(-24.762)`). -/
theorem dualBank114_valid_nonce_count_80 :
    dualBank114ValidThetaNum tagsV2D80 ^ 1000 * 2 ^ 24968 < (secpQ ^ 8) ^ 1000
    ∧ (secpQ ^ 8) ^ 1000 < dualBank114ValidThetaNum tagsV2D80 ^ 1000 * 2 ^ 24969 := by
  decide +kernel

end ExactValidCounts

end PQSB
