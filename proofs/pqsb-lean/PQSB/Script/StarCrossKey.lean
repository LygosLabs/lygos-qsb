/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Star-topology independent peeling bound and Cross-Key Lemma 1 algebraic bounds for
`OP_SIZE OP_PICK` star-topology locks (`tags-80-v2`, `tags-88-v2`, `tags-87`):

1. `star_peel_bound`: general Finset fiber peeling over `Fin 9 → ZMod q` for any fixed
   permutation `π : Fin 8 ≃ Fin 8`, combining per-`z_8` uniform sets `U i (z 8)` with
   non-uniform pair sets `E i ⊆ ZMod q × ZMod q`.
2. `star_matched_bound`: specializes `star_peel_bound` to matched-key star predicates
   `RelaxedAccepts C (D i) (s (f i)) (yHub) (yGate i) (z 8) (z i.castSucc)`, establishing
   the exact `arrNum` bound (`α < 2^(-79.999)` for `tags-80-v2`).
3. Cross-Key Lemma 1 over abstract `CurveData q E`:
   * `crossB_imp` / `crossB_card`: `pk_i = B_j` (`j ≠ i`, depth `d`, distinct `s_i ≠ ± s_j`);
   * `crossAi_imp` / `crossAi_card`: `pk_i = A_i` (depth `d`, `∀ v ≠ 1, yHub v ≠ yGate i v`);
   * `crossAj_imp` / `crossAj_card`: `pk_i = A_j` (`j ≠ i`, depth `d`, 3-variable triple bound).
4. `star_allkeys_bound_secp` and `tagV2CrossKey_target_80`: unconditional secp256k1 density
   bound over ALL 16 pubkeys `{A_0..7, B_0..7}` at EVERY gate and ALL 256 sighash types
   (`α^1000 * 2^79725 < 1`, i.e., `α < 2^(-79.725)`).
-/
module

public import PQSB.DualBank114
public import PQSB.Script.TagV2Bytecode

@[expose] public section

set_option exponentiation.threshold 600
set_option linter.concreteInstances false

namespace PQSB.Script

open Finset

/-! ### Section 1: General Star-Topology Independent Peeling Lemma -/

section StarPeel

variable {q : ℕ} [Fact q.Prime]

omit [Fact q.Prime] in
private theorem card_zmod_pi_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset (ZMod q)) (B : ι → ℕ) (hB : ∀ i, (P i).card ≤ B i) :
    (Fintype.piFinset P).card ≤ ∏ i : ι, B i := by
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_prod (fun i _ => hB i)

/-- Reconstruct a `Fin 9 → ZMod q` vector from its hub coordinate `z8 = z 8` and its 8 spoke
coordinates `fun i : Fin 8 => z i.castSucc`. -/
private def unsplitStar (z8 : ZMod q) (spokes : Fin 8 → ZMod q) : Fin 9 → ZMod q :=
  Fin.snoc spokes z8

omit [Fact q.Prime] in
private theorem unsplitStar_eq (z : Fin 9 → ZMod q) :
    unsplitStar (z (Fin.last 8)) (fun i : Fin 8 => z i.castSucc) = z := by
  funext k
  refine Fin.lastCases ?_ ?_ k
  · exact Fin.snoc_last _ _
  · intro i; exact Fin.snoc_castSucc _ _ i

open scoped Classical in
/-- Count of vectors `z : Fin 9 → ZMod q` with `∀ i : Fin 8, z i.castSucc ∈ U i (z 8)`. -/
theorem card_star_main (U : Fin 8 → ZMod q → Finset (ZMod q)) (u : Fin 8 → ℕ)
    (hU : ∀ i z8, (U i z8).card ≤ u i) :
    (univ.filter fun z : Fin 9 → ZMod q =>
      ∀ i : Fin 8, z i.castSucc ∈ U i (z (Fin.last 8))).card
      ≤ q * ∏ i : Fin 8, u i := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun z : Fin 9 → ZMod q =>
    ∀ i : Fin 8, z i.castSucc ∈ U i (z (Fin.last 8))
  have hsub : S ⊆ (univ : Finset (ZMod q)).biUnion fun z8 =>
      (Fintype.piFinset fun i : Fin 8 => U i z8).image (unsplitStar z8) := by
    intro z hz
    have hmem := (mem_filter.mp hz).2
    rw [mem_biUnion]
    refine ⟨z (Fin.last 8), mem_univ _, mem_image.mpr ⟨fun i => z i.castSucc, ?_, unsplitStar_eq z⟩⟩
    exact Fintype.mem_piFinset.mpr hmem
  calc S.card
      ≤ ∑ z8 : ZMod q, ((Fintype.piFinset fun i : Fin 8 => U i z8).image (unsplitStar z8)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _z8 : ZMod q, ∏ i : Fin 8, u i :=
        sum_le_sum fun z8 _ => card_image_le.trans (card_zmod_pi_subset _ u (fun i => hU i z8))
    _ = q * ∏ i : Fin 8, u i := by
        rw [sum_const, card_univ, ZMod.card, smul_eq_mul]

open scoped Classical in
/-- Count of vectors `z : Fin 9 → ZMod q` where `(z 8, z (π k)) ∈ E (π k)` and all earlier gates
`m < k` satisfy `z (π m) ∈ U (π m) (z 8)`. -/
theorem card_star_exc_step (π : Fin 8 ≃ Fin 8)
    (U : Fin 8 → ZMod q → Finset (ZMod q)) (E : Fin 8 → Finset (ZMod q × ZMod q))
    (u : Fin 8 → ℕ) (e : Fin 8 → ℕ)
    (hU : ∀ i z8, (U i z8).card ≤ u i) (hE : ∀ i, (E i).card ≤ e i) (k : Fin 8) :
    (univ.filter fun z : Fin 9 → ZMod q =>
      (∀ m : Fin 8, m < k → z (π m).castSucc ∈ U (π m) (z (Fin.last 8))) ∧
      (z (Fin.last 8), z (π k).castSucc) ∈ E (π k)).card
      ≤ (∏ m : Fin 8, if m < k then u (π m) else 1) * e (π k) * q ^ (7 - k.val) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun z : Fin 9 → ZMod q =>
    (∀ m : Fin 8, m < k → z (π m).castSucc ∈ U (π m) (z (Fin.last 8))) ∧
    (z (Fin.last 8), z (π k).castSucc) ∈ E (π k)
  let box : (ZMod q × ZMod q) → Fin 8 → Finset (ZMod q) := fun p m =>
    if m < k then U (π m) p.1 else if m = k then {p.2} else univ
  let recon : (ZMod q × ZMod q) → (Fin 8 → ZMod q) → (Fin 9 → ZMod q) :=
    fun p v => unsplitStar p.1 (fun i => v (π.symm i))
  have hsub : S ⊆ (E (π k)).biUnion fun p => (Fintype.piFinset (box p)).image (recon p) := by
    intro z hz
    obtain ⟨hprev, hEk⟩ := (mem_filter.mp hz).2
    rw [mem_biUnion]
    refine ⟨(z (Fin.last 8), z (π k).castSucc), hEk, mem_image.mpr ⟨fun m => z (π m).castSucc, ?_, ?_⟩⟩
    · rw [Fintype.mem_piFinset]
      intro m
      dsimp only [box]
      split_ifs with hlt heq
      · exact hprev m hlt
      · subst heq; exact mem_singleton_self _
      · exact mem_univ _
    · dsimp only [recon]
      have hsp : (fun i : Fin 8 => z (π (π.symm i)).castSucc) = fun i : Fin 8 => z i.castSucc := by
        funext i; simp
      rw [hsp, unsplitStar_eq]
  have hbox_card : ∀ p : ZMod q × ZMod q,
      (Fintype.piFinset (box p)).card ≤
        (∏ m : Fin 8, if m < k then u (π m) else 1) * q ^ (7 - k.val) := by
    intro p
    rw [Fintype.card_piFinset]
    have hle : ∀ m : Fin 8, (box p m).card ≤
        (if m < k then u (π m) else 1) * (if k < m then q else 1) := by
      intro m
      dsimp only [box]
      by_cases hlt : m < k
      · have hnot : ¬ k < m := not_lt.mpr (le_of_lt hlt)
        simp only [hlt, hnot, ↓reduceIte, mul_one]
        exact hU (π m) p.1
      · by_cases heq : m = k
        · subst heq
          simp
        · have hgt : k < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          simp only [hlt, heq, hgt, ↓reduceIte, one_mul, card_univ, ZMod.card, le_refl]
    calc ∏ m : Fin 8, (box p m).card
        ≤ ∏ m : Fin 8, ((if m < k then u (π m) else 1) * (if k < m then q else 1)) :=
          Finset.prod_le_prod fun m _ => hle m
      _ = (∏ m : Fin 8, if m < k then u (π m) else 1) * (∏ m : Fin 8, if k < m then q else 1) :=
          Finset.prod_mul_distrib
      _ = (∏ m : Fin 8, if m < k then u (π m) else 1) * q ^ (7 - k.val) := by
          congr 1
          rw [← Finset.prod_filter]
          rw [Finset.prod_const]
          congr 1
          have hcard : (univ.filter fun m : Fin 8 => k < m).card = 7 - k.val := by
            fin_cases k <;> decide
          exact hcard
  calc S.card
      ≤ ∑ p ∈ E (π k), ((Fintype.piFinset (box p)).image (recon p)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ E (π k), (∏ m : Fin 8, if m < k then u (π m) else 1) * q ^ (7 - k.val) :=
        sum_le_sum fun p _ => card_image_le.trans (hbox_card p)
    _ = (E (π k)).card * ((∏ m : Fin 8, if m < k then u (π m) else 1) * q ^ (7 - k.val)) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ e (π k) * ((∏ m : Fin 8, if m < k then u (π m) else 1) * q ^ (7 - k.val)) :=
        Nat.mul_le_mul_right _ (hE (π k))
    _ = (∏ m : Fin 8, if m < k then u (π m) else 1) * e (π k) * q ^ (7 - k.val) := by ring

open scoped Classical in
/-- **General star-topology independent peeling bound** for any permutation `π : Fin 8 ≃ Fin 8`. -/
theorem star_peel_bound (π : Fin 8 ≃ Fin 8)
    (U : Fin 8 → ZMod q → Finset (ZMod q)) (E : Fin 8 → Finset (ZMod q × ZMod q))
    (u : Fin 8 → ℕ) (e : Fin 8 → ℕ)
    (hU : ∀ i z8, (U i z8).card ≤ u i) (hE : ∀ i, (E i).card ≤ e i) :
    (univ.filter fun z : Fin 9 → ZMod q =>
      ∀ i : Fin 8, z i.castSucc ∈ U i (z (Fin.last 8)) ∨
        (z (Fin.last 8), z i.castSucc) ∈ E i).card
      ≤ q * (∏ i : Fin 8, u i) +
        ∑ k : Fin 8, (∏ m : Fin 8, if m < k then u (π m) else 1) * e (π k) * q ^ (7 - k.val) := by
  set S := univ.filter fun z : Fin 9 → ZMod q =>
    ∀ i : Fin 8, z i.castSucc ∈ U i (z (Fin.last 8)) ∨
      (z (Fin.last 8), z i.castSucc) ∈ E i
  set SMain := univ.filter fun z : Fin 9 → ZMod q =>
    ∀ i : Fin 8, z i.castSucc ∈ U i (z (Fin.last 8))
  let SExc : Fin 8 → Finset (Fin 9 → ZMod q) := fun k =>
    univ.filter fun z : Fin 9 → ZMod q =>
      (∀ m : Fin 8, m < k → z (π m).castSucc ∈ U (π m) (z (Fin.last 8))) ∧
      (z (Fin.last 8), z (π k).castSucc) ∈ E (π k)
  have hsub : S ⊆ SMain ∪ univ.biUnion SExc := by
    intro z hz
    have hall := (mem_filter.mp hz).2
    rw [mem_union]
    by_cases hm : ∀ k : Fin 8, z (π k).castSucc ∈ U (π k) (z (Fin.last 8))
    · left
      rw [mem_filter]
      refine ⟨mem_univ _, fun i => ?_⟩
      simpa using hm (π.symm i)
    · right
      push Not at hm
      set bad := univ.filter fun k : Fin 8 => z (π k).castSucc ∉ U (π k) (z (Fin.last 8))
      have hne : bad.Nonempty := by
        obtain ⟨k, hk⟩ := hm; exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
      let k0 := bad.min' hne
      have hk0_mem : k0 ∈ bad := min'_mem bad hne
      have hk0_notU : z (π k0).castSucc ∉ U (π k0) (z (Fin.last 8)) := (mem_filter.mp hk0_mem).2
      have hk0_E : (z (Fin.last 8), z (π k0).castSucc) ∈ E (π k0) :=
        (hall (π k0)).resolve_left hk0_notU
      have hprev : ∀ m : Fin 8, m < k0 → z (π m).castSucc ∈ U (π m) (z (Fin.last 8)) := by
        intro m hm'
        by_contra hnot
        have hm_bad : m ∈ bad := mem_filter.mpr ⟨mem_univ _, hnot⟩
        exact not_le_of_gt hm' (min'_le bad m hm_bad)
      rw [mem_biUnion]
      exact ⟨k0, mem_univ _, mem_filter.mpr ⟨mem_univ _, hprev, hk0_E⟩⟩
  calc S.card
      ≤ (SMain ∪ univ.biUnion SExc).card := card_le_card hsub
    _ ≤ SMain.card + (univ.biUnion SExc).card := card_union_le _ _
    _ ≤ SMain.card + ∑ k : Fin 8, (SExc k).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ q * (∏ i : Fin 8, u i) +
          ∑ k : Fin 8, (∏ m : Fin 8, if m < k then u (π m) else 1) * e (π k) * q ^ (7 - k.val) :=
        Nat.add_le_add (card_star_main U u hU)
          (sum_le_sum fun k _ => card_star_exc_step π U E u e hU hE k)

end StarPeel

/-! ### Section 2: Matched-Key Star-Topology Bound (exact `arrNum` bridge) -/

section StarMatched

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- Fixed-`z8` slice of the distance predicate `DistPred L (2 * (z8 - z_i)) s`:
`z_i = z8 - 2⁻¹ * d` for `d ∈ accSet q L s`, so cardinality is at most `4 * L`. -/
noncomputable def starMatchedU (L : ℕ) (s : ZMod q) (z8 : ZMod q) : Finset (ZMod q) :=
  (accSet q L s).image fun d => z8 - (2⁻¹ : ZMod q) * d

theorem card_starMatchedU_le (L : ℕ) (s z8 : ZMod q) :
    (starMatchedU L s z8).card ≤ 4 * L :=
  card_image_le.trans (card_accSet_le q L s)

theorem mem_starMatchedU_of_distPred {L : ℕ} (hq : q ≠ 2) (hL : 2 * L < q) {s z8 zi : ZMod q}
    (h : DistPred L (2 * (z8 - zi)) s) :
    zi ∈ starMatchedU L s z8 := by
  have h2 := two_ne_zero_zmod hq
  rw [starMatchedU, mem_image]
  refine ⟨2 * (z8 - zi), (distPred_iff_mem_accSet hL _ _).mp h, ?_⟩
  have hmul : (2⁻¹ : ZMod q) * (2 * (z8 - zi)) = z8 - zi := by
    rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  rw [hmul]; ring

open scoped Classical in
/-- For a single fixed `f : Fin 8 → Fin N`, matched-key star acceptance on `(z 8, z i)` is
bounded by the exact `star_peel_bound` for ANY permutation `π : Fin 8 ≃ Fin 8`. -/
theorem star_matched_fixed_f (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} (D : Fin 8 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (π : Fin 8 ≃ Fin 8)
    (s : Fin N → ZMod q) (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (f : Fin 8 → Fin N) :
    (univ.filter fun z : Fin 9 → ZMod q =>
      ∀ i : Fin 8, RelaxedAccepts C (D i) (s (f i)) yHub (yGate i)
        (z (Fin.last 8)) (z i.castSucc)).card
      ≤ q * (∏ i : Fin 8, 4 * Lmax (D i - 7 - derLen C.r.val)) +
        ∑ k : Fin 8,
          (∏ m : Fin 8, if m < k then 4 * Lmax (D (π m) - 7 - derLen C.r.val) else 1) *
          excCount C (D (π k)) * q ^ (7 - k.val) := by
  let U : Fin 8 → ZMod q → Finset (ZMod q) := fun i =>
    starMatchedU (Lmax (D i - 7 - derLen C.r.val)) (s (f i))
  let Exc : Fin 8 → Finset (ZMod q × ZMod q) := fun i =>
    excSet C (D i) (s (f i)) yHub (yGate i)
  have hsub : (univ.filter fun z : Fin 9 → ZMod q =>
      ∀ i : Fin 8, RelaxedAccepts C (D i) (s (f i)) yHub (yGate i)
        (z (Fin.last 8)) (z i.castSucc)) ⊆
      univ.filter fun z : Fin 9 → ZMod q =>
        ∀ i : Fin 8, z i.castSucc ∈ U i (z (Fin.last 8)) ∨
          (z (Fin.last 8), z i.castSucc) ∈ Exc i := by
    intro z hz
    rw [mem_filter] at hz ⊢
    refine ⟨mem_univ _, fun i => ?_⟩
    rcases relaxed_imp C hq hfr (hL i) (hz.2 i) with hd | he
    · exact Or.inl (mem_starMatchedU_of_distPred hq (hL i) hd)
    · exact Or.inr he
  exact (card_le_card hsub).trans
    (star_peel_bound π U Exc
      (fun i => 4 * Lmax (D i - 7 - derLen C.r.val)) (fun i => excCount C (D i))
      (fun i z8 => card_starMatchedU_le _ _ _)
      (fun i => card_excSet_le C hneg (D i) (s (f i)) yHub (yGate i)))

/-- Peeling permutation placing `tags-80-v2` gates in sorted order `[57, 58, 59×6]`:
`π = ![5, 6, 0, 1, 2, 3, 4, 7]`. -/
def tagV2SortedPerm : Fin 8 ≃ Fin 8 where
  toFun := ![5, 6, 0, 1, 2, 3, 4, 7]
  invFun := ![2, 3, 4, 5, 6, 0, 1, 7]
  left_inv := by decide
  right_inv := by decide

theorem tagV2D80_comp_sortedPerm (k : Fin 8) :
    tagV2D80 (tagV2SortedPerm k) = PQSB.tagsV2D80Sorted k := by
  fin_cases k <;> rfl

end StarMatched

/-! ### Section 3: Cross-Key Lemma 1 over Abstract `CurveData q E` -/

section CrossKeyLemma1

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
variable (C : CurveData q E)

/-- Auxiliary fiber lemma for any `x` with `C.c ≤ x.val`: every two nonzero points in the
`x`-fiber are equal or opposites (`V = U ∨ V = -U`), extending `CurveData.fiber_r`. -/
theorem fiber_two_points (hq : q ≠ 2) {x : ZMod q} (hx : C.c ≤ x.val)
    {U V : E} (hU : U ≠ 0) (hV : V ≠ 0) (hxU : C.xc U = x) (hxV : C.xc V = x) :
    V = U ∨ V = -U := by
  by_contra hcon
  rw [not_or] at hcon
  have hcard : (C.fib x).card ≤ 2 := by
    have := C.card_fib x
    rwa [ite_eq_right (by omega)] at this
  have hU_ne_neg : U ≠ -U := by
    intro h
    have h2 : (2 : ZMod q) • U = (0 : ZMod q) • U := by
      rw [two_smul, zero_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
    exact two_ne_zero_zmod hq (smul_gen_injective hU h2)
  have h1 : U ∈ C.fib x := hxU ▸ C.mem_fib U hU
  have h2 : -U ∈ C.fib x := by
    have := C.mem_fib (-U) (neg_ne_zero.mpr hU)
    rwa [C.xc_neg, hxU] at this
  have h3 : V ∈ C.fib x := hxV ▸ C.mem_fib V hV
  have : 2 < (C.fib x).card :=
    Finset.two_lt_card.mpr ⟨U, h1, -U, h2, V, h3, hU_ne_neg, Ne.symm hcon.1, Ne.symm hcon.2⟩
  omega

/-- **Cross-Key Predicate `B_j` (`j ≠ i`):** gate `i` verifies `Σ_i` under `A_i` at `z_i` and
`T_i` (depth `≤ D`) under `B_j` at `dig yGate v z_i`, while Hub `D_8` verifies `Σ_j` under `B_j`
at `z_8` and `T_i` under `A_i` at `dig yHub v z_8`. -/
def CrossKeyBAccepts (D : ℕ) (si sj : ZMod q) (yHub yGate : Fin 256 → ZMod q)
    (z8 zi : ZMod q) : Prop :=
  ∃ (Ai Bj : E) (x t : ℕ) (v : Fin 256),
    0 < x ∧ x < q ∧ 0 < t ∧ t < q ∧ derLen x + derLen t + 7 ≤ D ∧
    ECV C.G C.xc Ai zi C.r si ∧
    ECV C.G C.xc Bj z8 C.r sj ∧
    ECV C.G C.xc Bj (dig yGate v zi) (x : ZMod q) (t : ZMod q) ∧
    ECV C.G C.xc Ai (dig yHub v z8) (x : ZMod q) (t : ZMod q)

/-- Fixed-`z8` uniform set for `CrossKeyBAccepts` (`v = 1, x = ±r`):
* `x = r`: `2 a t = e si + f sj` fixes `z8 - zi` to at most 8 values (`(e, f, a) ∈ {±1}^3`);
* `x = -r`: `z8 + zi ∈ sumsNeg C D si` gives at most `4 * Lmax (D - 7 - derLen (-C.r).val)` values. -/
noncomputable def crossBU (D : ℕ) (si sj z8 : ZMod q) : Finset (ZMod q) :=
  ((signs q ×ˢ signs q).image fun ef =>
    z8 - (4⁻¹ : ZMod q) * (ef.2 * sj - ef.1 * si)) ∪
  ((sumsNeg C D si).image fun sm => sm - z8)

/-- Non-uniform pair set for `CrossKeyBAccepts` (`(v = 1, x ∉ {±r}) ∨ v ≠ 1`). -/
noncomputable def crossBE (D : ℕ) (si sj : ZMod q) (yHub yGate : Fin 256 → ZMod q) :
    Finset (ZMod q × ZMod q) :=
  ((pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image fun idx4 =>
    ((C.r * cval C si p.1 p.2 idx4.1 idx4.2.2.1 + (p.1 : ZMod q) * cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2)
        / (C.r ^ 2 - (p.1 : ZMod q) ^ 2),
     ((p.1 : ZMod q) * cval C si p.1 p.2 idx4.1 idx4.2.2.1 + C.r * cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2)
        / (C.r ^ 2 - (p.1 : ZMod q) ^ 2))) ∪
  (((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
    (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image fun idx4 =>
      ((C.r * yGate v - cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / (p.1 : ZMod q),
       (C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)))

theorem card_crossBU_le (hneg : C.c ≤ (-C.r).val) (D : ℕ) (si sj z8 : ZMod q) :
    (crossBU C D si sj z8).card ≤ 8 + 4 * Lmax (D - 7 - derLen (-C.r).val) := by
  have hfib : (C.fib (-C.r)).card ≤ 2 := by
    have := C.card_fib (-C.r)
    rwa [ite_eq_right (by omega)] at this
  have hsums : (sumsNeg C D si).card ≤ 4 * Lmax (D - 7 - derLen (-C.r).val) := by
    unfold sumsNeg
    refine card_image_le.trans ?_
    rw [card_product, card_product, Nat.card_Icc, Nat.add_sub_cancel]
    calc Lmax (D - 7 - derLen (-C.r).val) * ((C.fib (-C.r)).card * (signs q).card)
        ≤ Lmax (D - 7 - derLen (-C.r).val) * (2 * 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hfib (card_signs_le q))
      _ = 4 * Lmax (D - 7 - derLen (-C.r).val) := by ring
  have h1 : ((signs q ×ˢ signs q).image fun ef =>
      z8 - (4⁻¹ : ZMod q) * (ef.2 * sj - ef.1 * si)).card ≤ 8 := by
    refine card_image_le.trans ?_
    rw [card_product]
    have hs := card_signs_le q
    calc (signs q).card * (signs q).card ≤ 2 * 2 := Nat.mul_le_mul hs hs
      _ ≤ 8 := by decide
  exact (card_union_le _ _).trans (Nat.add_le_add h1 (card_image_le.trans hsums))

theorem card_crossBE_le (D : ℕ) (si sj : ZMod q) (yHub yGate : Fin 256 → ZMod q) :
    (crossBE C D si sj yHub yGate).card ≤ 256 * (16 * KD q D + 48 * JD q C.c D) := by
  unfold crossBE
  have h1 := card_image_idx_le C
    (fun p idx4 =>
      ((C.r * cval C si p.1 p.2 idx4.1 idx4.2.2.1 + (p.1 : ZMod q) * cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2)
          / (C.r ^ 2 - (p.1 : ZMod q) ^ 2),
       ((p.1 : ZMod q) * cval C si p.1 p.2 idx4.1 idx4.2.2.1 + C.r * cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2)
          / (C.r ^ 2 - (p.1 : ZMod q) ^ 2))) D
  have h2 : (((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
      (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image fun idx4 =>
        ((C.r * yGate v - cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / (p.1 : ZMod q),
         (C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q))).card
      ≤ 255 * (16 * KD q D + 48 * JD q C.c D) := by
    calc _ ≤ ∑ v ∈ (univ : Finset (Fin 256)).erase 1,
            ((pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image fun idx4 =>
              ((C.r * yGate v - cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / (p.1 : ZMod q),
               (C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q))).card :=
          card_biUnion_le
      _ ≤ ∑ _v ∈ (univ : Finset (Fin 256)).erase 1, (16 * KD q D + 48 * JD q C.c D) :=
          sum_le_sum fun v _ => card_image_idx_le C _ D
      _ = 255 * (16 * KD q D + 48 * JD q C.c D) := by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
  exact (card_union_le _ _).trans (by omega)

/-- **Cross-Key Lemma 1 (`B_j`, `j ≠ i`):** when `si ≠ sj` and `si ≠ -sj`, every accepting
`(z8, zi)` lands in `crossBU` (uniform per `z8`) or `crossBE` (pair-counted). -/
theorem crossB_imp (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {D : ℕ} {si sj : ZMod q} (hne1 : si ≠ sj) (hne2 : si ≠ -sj)
    {yHub yGate : Fin 256 → ZMod q} {z8 zi : ZMod q}
    (h : CrossKeyBAccepts C D si sj yHub yGate z8 zi) :
    zi ∈ crossBU C D si sj z8 ∨ (z8, zi) ∈ crossBE C D si sj yHub yGate := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨Ai, Bj, x, t, v, hx0, hxq, ht0, htq, hlen, hA1, hB0, hBT, hAT⟩ := h
  obtain ⟨e, he, h1⟩ := opening_eq C hfr hA1
  obtain ⟨f, hf, h2⟩ := opening_eq C hfr hB0
  obtain ⟨U, hU, hxU, h4⟩ := hAT.exists_point
  obtain ⟨V, hV, hxV, h3⟩ := hBT.exists_point
  have hUfib : U ∈ C.fib (x : ZMod q) := hxU ▸ C.mem_fib U hU
  have hVfib : V ∈ C.fib (x : ZMod q) := hxV ▸ C.mem_fib V hV
  have hp : (x, t) ∈ pairsD q D := mem_pairsD.mpr ⟨⟨hx0, hxq⟩, ⟨ht0, htq⟩, hlen⟩
  have hsign : ∀ g : ZMod q, (g = 1 ∨ g = -1) → g ∈ signs q := fun g hg => by
    simp only [signs, mem_insert, mem_singleton]; exact hg
  have hi : (e, f, U, V) ∈ idx C (x : ZMod q) := by
    simp only [idx, mem_product]
    exact ⟨hsign e he, hsign f hf, hUfib, hVfib⟩
  have hx0' : (x : ZMod q) ≠ 0 := by
    intro h0; have := ZMod.val_cast_of_lt hxq; rw [h0, ZMod.val_zero] at this; omega
  by_cases hv : v = 1
  · subst hv
    rw [dig, ite_eq_left rfl] at h3 h4
    by_cases hxr : (x : ZMod q) = C.r
    · left
      rw [hxr] at h3 h4 hxU hxV
      obtain ⟨a, ha, hUa⟩ : ∃ a : ZMod q, (a = 1 ∨ a = -1) ∧ U = a • C.R := by
        rcases hfr U hU hxU with rfl | rfl
        · exact ⟨1, Or.inl rfl, (one_smul _ _).symm⟩
        · exact ⟨-1, Or.inr rfl, (neg_one_smul _ _).symm⟩
      obtain ⟨b, hb, hVb⟩ : ∃ b : ZMod q, (b = 1 ∨ b = -1) ∧ V = b • C.R := by
        rcases hfr V hV hxV with rfl | rfl
        · exact ⟨1, Or.inl rfl, (one_smul _ _).symm⟩
        · exact ⟨-1, Or.inr rfl, (neg_one_smul _ _).symm⟩
      have h4' : z8 • C.G + C.r • Ai = (a * (t : ZMod q)) • C.R := by
        rw [h4, hUa, smul_smul, mul_comm]
      have h3' : zi • C.G + C.r • Bj = (b * (t : ZMod q)) • C.R := by
        rw [h3, hVb, smul_smul, mul_comm]
      have eqA : 2 * (z8 - zi) + e * si = a * (t : ZMod q) := fixed_r_relation C hq h1 h4'
      have eqB : 2 * (z8 - zi) + b * (t : ZMod q) = f * sj := by
        have h' := fixed_r_relation C hq h3' h2
        linear_combination h'
      have h2ne := two_ne_zero_zmod hq
      have h4ne : (4 : ZMod q) ≠ 0 := by
        have : (4 : ZMod q) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2ne h2ne
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · -- a = 1, b = 1: adding eqA and eqB cancels t!
        have h4z : 4 * (z8 - zi) = f * sj - e * si := by linear_combination eqA + eqB
        have hzi : zi = z8 - (4⁻¹ : ZMod q) * (f * sj - e * si) := by
          rw [← h4z]
          have : (4⁻¹ : ZMod q) * (4 * (z8 - zi)) = z8 - zi := by
            rw [← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]
          rw [this]; ring
        rw [crossBU, mem_union]
        exact Or.inl (mem_image.mpr ⟨(e, f), mem_product.mpr ⟨hsign e he, hsign f hf⟩, hzi.symm⟩)
      · -- a = 1, b = -1: subtracting gives e*si + f*sj = 0, contradicting si ≠ ±sj!
        exfalso
        have h0 : e * si + f * sj = 0 := by linear_combination eqA - eqB
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact hne2 (by linear_combination h0)
        · exact hne1 (by linear_combination h0)
        · exact hne1 (by linear_combination -h0)
        · exact hne2 (by linear_combination -h0)
      · -- a = -1, b = 1: subtracting gives e*si + f*sj = 0!
        exfalso
        have h0 : e * si + f * sj = 0 := by linear_combination eqA - eqB
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact hne2 (by linear_combination h0)
        · exact hne1 (by linear_combination h0)
        · exact hne1 (by linear_combination -h0)
        · exact hne2 (by linear_combination -h0)
      · -- a = -1, b = -1: adding eqA and eqB cancels t!
        have h4z : 4 * (z8 - zi) = f * sj - e * si := by linear_combination eqA + eqB
        have hzi : zi = z8 - (4⁻¹ : ZMod q) * (f * sj - e * si) := by
          rw [← h4z]
          have : (4⁻¹ : ZMod q) * (4 * (z8 - zi)) = z8 - zi := by
            rw [← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]
          rw [this]; ring
        rw [crossBU, mem_union]
        exact Or.inl (mem_image.mpr ⟨(e, f), mem_product.mpr ⟨hsign e he, hsign f hf⟩, hzi.symm⟩)
    · by_cases hxnr : (x : ZMod q) = -C.r
      · left
        have hxval : x = (-C.r).val := by rw [← hxnr, ZMod.val_cast_of_lt hxq]
        have htL : t ≤ Lmax (D - 7 - derLen (-C.r).val) := by
          rw [← hxval]; exact le_Lmax_of_len ht0 hlen
        rw [hxnr] at h4 hUfib
        have hsum : (z8 + zi) • C.G = (t : ZMod q) • U + (e * si) • C.R := by
          linear_combination (norm := module) h4 + h1
        have hsum' : z8 + zi = C.coord ((t : ZMod q) • U + (e * si) • C.R) := by
          rw [← hsum, C.coord_smul]
        have hmem : z8 + zi ∈ sumsNeg C D si := by
          unfold sumsNeg; rw [mem_image]
          exact ⟨(t, U, e), by simp only [mem_product, mem_Icc]; exact ⟨⟨ht0, htL⟩, hUfib, hsign e he⟩,
            hsum'.symm⟩
        rw [crossBU, mem_union]
        exact Or.inr (mem_image.mpr ⟨z8 + zi, hmem, by ring⟩)
      · right
        have c1 := cval_eq C h1 h4
        have c2 := cval_eq C h2 h3
        have hdet : C.r ^ 2 - (x : ZMod q) ^ 2 ≠ 0 := by
          have hfac : C.r ^ 2 - (x : ZMod q) ^ 2 = (C.r - x) * (C.r + x) := by ring
          rw [hfac]
          refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm hxr)) ?_
          intro h0; exact hxnr (by linear_combination h0)
        rw [crossBE, mem_union]
        left
        rw [mem_biUnion]
        refine ⟨(x, t), hp, mem_image.mpr ⟨(e, f, U, V), hi, ?_⟩⟩
        simp only [Prod.mk.injEq]
        rw [← c1, ← c2]
        constructor
        · rw [div_eq_iff hdet]; ring
        · rw [div_eq_iff hdet]; ring
  · right
    rw [dig, ite_eq_right hv] at h3 h4
    have c1 := cval_eq C h1 h4
    have c2 := cval_eq C h2 h3
    rw [crossBE, mem_union]
    right
    rw [mem_biUnion]
    refine ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, mem_biUnion.mpr ⟨(x, t), hp,
      mem_image.mpr ⟨(e, f, U, V), hi, ?_⟩⟩⟩
    simp only [Prod.mk.injEq]
    rw [← c1, ← c2]
    constructor
    · rw [div_eq_iff hx0']; ring
    · rw [div_eq_iff hx0']; ring

/-- **Cross-Key Predicate `A_i`:** gate `i` verifies `Σ_i` under `A_i` at `z_i` and `T_i`
(depth `≤ D`) under `A_i` at `dig yGate v z_i`, while Hub `D_8` verifies `T_i` under `A_i` at
`dig yHub v z_8`. -/
def CrossKeyAiAccepts (D : ℕ) (si : ZMod q) (yHub yGate : Fin 256 → ZMod q)
    (z8 zi : ZMod q) : Prop :=
  ∃ (Ai : E) (x t : ℕ) (v : Fin 256),
    0 < x ∧ x < q ∧ 0 < t ∧ t < q ∧ derLen x + derLen t + 7 ≤ D ∧
    ECV C.G C.xc Ai zi C.r si ∧
    ECV C.G C.xc Ai (dig yGate v zi) (x : ZMod q) (t : ZMod q) ∧
    ECV C.G C.xc Ai (dig yHub v z8) (x : ZMod q) (t : ZMod q)

/-- Fixed-`z8` uniform set for `CrossKeyAiAccepts`, covering `(v = 1, x = ±r)` and `v ≠ 1`
(under `∀ v ≠ 1, yHub v ≠ yGate v`). -/
noncomputable def crossAiU (D : ℕ) (si : ZMod q) (yHub yGate : Fin 256 → ZMod q)
    (z8 : ZMod q) : Finset (ZMod q) :=
  -- (1) v = 1, x = r: z8 - zi ∈ {0, si, -si} (3 values)
  ({z8, z8 - si, z8 + si} : Finset (ZMod q)) ∪
  -- (2) v = 1, x = -r: z8 + zi ∈ sumsNeg C D si
  ((sumsNeg C D si).image fun sm => sm - z8) ∪
  -- (3) v ≠ 1: Δ•G = t•(U - V) determines (x, t, U), which fixes zi = (r*yHub v - cval)/x!
  (((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
    (signs q).biUnion fun e =>
      -- Subcase x < C.c: (x, U, V) determines t uniquely via invFun on (U - V)
      ((Ico 1 C.c).biUnion fun x =>
        (C.fib (x : ZMod q) ×ˢ C.fib (x : ZMod q)).image fun UV =>
          let tZ : ZMod q := Function.invFun (fun k : ZMod q => k • (UV.1 - UV.2))
            ((yHub v - yGate v) • C.G)
          (C.r * yHub v - C.coord ((C.r * tZ) • UV.1 - ((x : ZMod q) * (e * si)) • C.R))
            / (x : ZMod q)) ∪
      -- Subcase C.c ≤ x, derLen t ≤ (D - 7) / 2: t determines U = ((2*t)⁻¹*(yHub-yGate))•G, x = xc U
      ((Icc 1 (Lmax ((D - 7) / 2))).image fun t : ℕ =>
        let U : E := (((2 * (t : ZMod q))⁻¹ * (yHub v - yGate v)) • C.G)
        let xZ : ZMod q := C.xc U
        (C.r * yHub v - C.coord ((C.r * (t : ZMod q)) • U - (xZ * (e * si)) • C.R)) / xZ) ∪
      -- Subcase C.c ≤ x < q, derLen x ≤ (D - 7) / 2: (x, U) determines t uniquely via invFun on (2•U)
      (((Icc 1 (Lmax ((D - 7) / 2))).filter fun x => C.c ≤ x ∧ x < q).biUnion fun x =>
        (C.fib (x : ZMod q)).image fun U =>
          let tZ : ZMod q := Function.invFun (fun k : ZMod q => k • ((2 : ZMod q) • U))
            ((yHub v - yGate v) • C.G)
          (C.r * yHub v - C.coord ((C.r * tZ) • U - ((x : ZMod q) * (e * si)) • C.R))
            / (x : ZMod q)))

/-- Non-uniform pair set for `CrossKeyAiAccepts` (`v = 1, x ∉ {±r}`):
`(r - x) zi = cval(V)` and `r z8 - x zi = cval(U)`. -/
noncomputable def crossAiE (D : ℕ) (si : ZMod q) : Finset (ZMod q × ZMod q) :=
  (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image fun idx4 =>
    let zi := cval C si p.1 p.2 idx4.1 idx4.2.2.2 / (C.r - (p.1 : ZMod q))
    let z8 := (cval C si p.1 p.2 idx4.1 idx4.2.2.1 + (p.1 : ZMod q) * zi) / C.r
    (z8, zi)

theorem card_crossAiE_le (D : ℕ) (si : ZMod q) :
    (crossAiE C D si).card ≤ 16 * KD q D + 48 * JD q C.c D :=
  card_image_idx_le C _ D

theorem card_crossAiU_le (hneg : C.c ≤ (-C.r).val) (D : ℕ) (si : ZMod q)
    (yHub yGate : Fin 256 → ZMod q) (z8 : ZMod q) :
    (crossAiU C D si yHub yGate z8).card
      ≤ 3 + 4 * Lmax (D - 7 - derLen (-C.r).val) +
        255 * 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2)) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hfib_nr : (C.fib (-C.r)).card ≤ 2 := by
    have := C.card_fib (-C.r); rwa [ite_eq_right (by omega)] at this
  have hsums : (sumsNeg C D si).card ≤ 4 * Lmax (D - 7 - derLen (-C.r).val) := by
    unfold sumsNeg
    refine card_image_le.trans ?_
    rw [card_product, card_product, Nat.card_Icc, Nat.add_sub_cancel]
    calc Lmax (D - 7 - derLen (-C.r).val) * ((C.fib (-C.r)).card * (signs q).card)
        ≤ Lmax (D - 7 - derLen (-C.r).val) * (2 * 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hfib_nr (card_signs_le q))
      _ = 4 * Lmax (D - 7 - derLen (-C.r).val) := by ring
  have h3 : ({z8, z8 - si, z8 + si} : Finset (ZMod q)).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
  let inner : Fin 256 → ZMod q → Finset (ZMod q) := fun v e =>
    ((Ico 1 C.c).biUnion fun x =>
      (C.fib (x : ZMod q) ×ˢ C.fib (x : ZMod q)).image fun UV =>
        let tZ : ZMod q := Function.invFun (fun k : ZMod q => k • (UV.1 - UV.2))
          ((yHub v - yGate v) • C.G)
        (C.r * yHub v - C.coord ((C.r * tZ) • UV.1 - ((x : ZMod q) * (e * si)) • C.R))
          / (x : ZMod q)) ∪
    ((Icc 1 (Lmax ((D - 7) / 2))).image fun t : ℕ =>
      let U : E := (((2 * (t : ZMod q))⁻¹ * (yHub v - yGate v)) • C.G)
      let xZ : ZMod q := C.xc U
      (C.r * yHub v - C.coord ((C.r * (t : ZMod q)) • U - (xZ * (e * si)) • C.R)) / xZ) ∪
    (((Icc 1 (Lmax ((D - 7) / 2))).filter fun x => C.c ≤ x ∧ x < q).biUnion fun x =>
      (C.fib (x : ZMod q)).image fun U =>
        let tZ : ZMod q := Function.invFun (fun k : ZMod q => k • ((2 : ZMod q) • U))
          ((yHub v - yGate v) • C.G)
        (C.r * yHub v - C.coord ((C.r * tZ) • U - ((x : ZMod q) * (e * si)) • C.R))
          / (x : ZMod q))
  have hv_inner : ∀ (v : Fin 256) (e : ZMod q),
      (inner v e).card ≤ 16 * C.c + 3 * Lmax ((D - 7) / 2) := by
    intro v e
    dsimp only [inner]
    have hA : ((Ico 1 C.c).biUnion fun x =>
        (C.fib (x : ZMod q) ×ˢ C.fib (x : ZMod q)).image fun UV =>
          let tZ : ZMod q := Function.invFun (fun k : ZMod q => k • (UV.1 - UV.2))
            ((yHub v - yGate v) • C.G)
          (C.r * yHub v - C.coord ((C.r * tZ) • UV.1 - ((x : ZMod q) * (e * si)) • C.R))
            / (x : ZMod q)).card ≤ 16 * C.c := by
      calc _ ≤ ∑ x ∈ Ico 1 C.c, ((C.fib (x : ZMod q) ×ˢ C.fib (x : ZMod q)).image _).card :=
            card_biUnion_le
        _ ≤ ∑ _x ∈ Ico 1 C.c, 16 := by
            apply sum_le_sum; intro x _
            refine card_image_le.trans ?_
            rw [card_product]
            have hfx : (C.fib (x : ZMod q)).card ≤ 4 := by
              have := C.card_fib (x : ZMod q); split_ifs at this <;> omega
            exact Nat.mul_le_mul hfx hfx
        _ = (Ico 1 C.c).card * 16 := by rw [sum_const, smul_eq_mul]
        _ ≤ C.c * 16 := Nat.mul_le_mul_right 16 (by rw [Nat.card_Ico]; omega)
        _ = 16 * C.c := mul_comm _ _
    have hB : ((Icc 1 (Lmax ((D - 7) / 2))).image fun t : ℕ =>
        let U : E := (((2 * (t : ZMod q))⁻¹ * (yHub v - yGate v)) • C.G)
        let xZ : ZMod q := C.xc U
        (C.r * yHub v - C.coord ((C.r * (t : ZMod q)) • U - (xZ * (e * si)) • C.R)) / xZ).card
        ≤ Lmax ((D - 7) / 2) := by
      refine card_image_le.trans ?_
      rw [Nat.card_Icc]; omega
    have hC : (((Icc 1 (Lmax ((D - 7) / 2))).filter fun x => C.c ≤ x ∧ x < q).biUnion fun x =>
        (C.fib (x : ZMod q)).image fun U =>
          let tZ : ZMod q := Function.invFun (fun k : ZMod q => k • ((2 : ZMod q) • U))
            ((yHub v - yGate v) • C.G)
          (C.r * yHub v - C.coord ((C.r * tZ) • U - ((x : ZMod q) * (e * si)) • C.R))
            / (x : ZMod q)).card
        ≤ 2 * Lmax ((D - 7) / 2) := by
      calc _ ≤ ∑ x ∈ (Icc 1 (Lmax ((D - 7) / 2))).filter (fun x => C.c ≤ x ∧ x < q),
            ((C.fib (x : ZMod q)).image _).card := card_biUnion_le
        _ ≤ ∑ _x ∈ (Icc 1 (Lmax ((D - 7) / 2))).filter (fun x => C.c ≤ x ∧ x < q), 2 := by
            apply sum_le_sum; intro x hx
            obtain ⟨hge, hlt⟩ := (mem_filter.mp hx).2
            refine card_image_le.trans ?_
            have hfx := C.card_fib (x : ZMod q)
            rw [ZMod.val_cast_of_lt hlt, ite_eq_right (by omega)] at hfx
            exact hfx
        _ = ((Icc 1 (Lmax ((D - 7) / 2))).filter (fun x => C.c ≤ x ∧ x < q)).card * 2 := by
            rw [sum_const, smul_eq_mul]
        _ ≤ (Icc 1 (Lmax ((D - 7) / 2))).card * 2 := Nat.mul_le_mul_right 2 (card_filter_le _ _)
        _ = 2 * Lmax ((D - 7) / 2) := by rw [Nat.card_Icc]; omega
    have hAB := (card_union_le _ _).trans (Nat.add_le_add hA hB)
    exact (card_union_le _ _).trans ((Nat.add_le_add hAB hC).trans (by omega))
  have hv_all : (((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
      (signs q).biUnion fun e => inner v e).card
      ≤ 255 * 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2)) := by
    calc _ ≤ ∑ v ∈ (univ : Finset (Fin 256)).erase 1,
            ((signs q).biUnion fun e => inner v e).card := card_biUnion_le
      _ ≤ ∑ v ∈ (univ : Finset (Fin 256)).erase 1,
            (2 * (16 * C.c + 3 * Lmax ((D - 7) / 2))) := by
          apply sum_le_sum; intro v _
          calc _ ≤ ∑ e ∈ signs q, (inner v e).card := card_biUnion_le
            _ ≤ ∑ _e ∈ signs q, (16 * C.c + 3 * Lmax ((D - 7) / 2)) :=
                sum_le_sum fun e _ => hv_inner v e
            _ = (signs q).card * (16 * C.c + 3 * Lmax ((D - 7) / 2)) := by
                rw [sum_const, smul_eq_mul]
            _ ≤ 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2)) :=
                Nat.mul_le_mul_right _ (card_signs_le q)
      _ = 255 * 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2)) := by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have h2 : ((sumsNeg C D si).image fun sm => sm - z8).card ≤ 4 * Lmax (D - 7 - derLen (-C.r).val) :=
    card_image_le.trans hsums
  have hu : (crossAiU C D si yHub yGate z8).card ≤
      (({z8, z8 - si, z8 + si} : Finset (ZMod q)) ∪
        ((sumsNeg C D si).image fun sm => sm - z8)).card +
      (((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
        (signs q).biUnion fun e => inner v e).card :=
    card_union_le _ _
  have hu2 := card_union_le
    ({z8, z8 - si, z8 + si} : Finset (ZMod q))
    ((sumsNeg C D si).image fun sm => sm - z8)
  omega

/-- **Cross-Key Lemma 1 (`A_i`):** when `∀ v ≠ 1, yHub v ≠ yGate v`, every accepting `(z8, zi)`
lands in `crossAiU` (uniform per `z8`) or `crossAiE` (`v = 1, x ∉ {±r}`). -/
theorem crossAi_imp (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {D : ℕ} {si : ZMod q} {yHub yGate : Fin 256 → ZMod q}
    (hdiff : ∀ v : Fin 256, v ≠ 1 → yHub v ≠ yGate v)
    {z8 zi : ZMod q}
    (h : CrossKeyAiAccepts C D si yHub yGate z8 zi) :
    zi ∈ crossAiU C D si yHub yGate z8 ∨ (z8, zi) ∈ crossAiE C D si := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨Ai, x, t, v, hx0, hxq, ht0, htq, hlen, hA1, hATg, hATh⟩ := h
  have hr_ne : C.r ≠ 0 := hA1.2.1
  obtain ⟨e, he, h1⟩ := opening_eq C hfr hA1
  obtain ⟨U, hU, hxU, h4⟩ := hATh.exists_point
  obtain ⟨V, hV, hxV, h3⟩ := hATg.exists_point
  have hUfib : U ∈ C.fib (x : ZMod q) := hxU ▸ C.mem_fib U hU
  have hVfib : V ∈ C.fib (x : ZMod q) := hxV ▸ C.mem_fib V hV
  have hp : (x, t) ∈ pairsD q D := mem_pairsD.mpr ⟨⟨hx0, hxq⟩, ⟨ht0, htq⟩, hlen⟩
  have hsign : ∀ g : ZMod q, (g = 1 ∨ g = -1) → g ∈ signs q := fun g hg => by
    simp only [signs, mem_insert, mem_singleton]; exact hg
  have hx0' : (x : ZMod q) ≠ 0 := by
    intro h0; have := ZMod.val_cast_of_lt hxq; rw [h0, ZMod.val_zero] at this; omega
  have ht0' : (t : ZMod q) ≠ 0 := by
    intro h0; have := ZMod.val_cast_of_lt htq; rw [h0, ZMod.val_zero] at this; omega
  by_cases hv : v = 1
  · subst hv
    rw [dig, ite_eq_left rfl] at h3 h4
    by_cases hxr : (x : ZMod q) = C.r
    · left
      rw [hxr] at h3 h4 hxU hxV
      obtain ⟨a, ha, hUa⟩ : ∃ a : ZMod q, (a = 1 ∨ a = -1) ∧ U = a • C.R := by
        rcases hfr U hU hxU with rfl | rfl
        · exact ⟨1, Or.inl rfl, (one_smul _ _).symm⟩
        · exact ⟨-1, Or.inr rfl, (neg_one_smul _ _).symm⟩
      obtain ⟨b, hb, hVb⟩ : ∃ b : ZMod q, (b = 1 ∨ b = -1) ∧ V = b • C.R := by
        rcases hfr V hV hxV with rfl | rfl
        · exact ⟨1, Or.inl rfl, (one_smul _ _).symm⟩
        · exact ⟨-1, Or.inr rfl, (neg_one_smul _ _).symm⟩
      have h4' : z8 • C.G + C.r • Ai = (a * (t : ZMod q)) • C.R := by
        rw [h4, hUa, smul_smul, mul_comm]
      have h3' : zi • C.G + C.r • Ai = (b * (t : ZMod q)) • C.R := by
        rw [h3, hVb, smul_smul, mul_comm]
      have eq1 : 2 * (z8 - zi) + e * si = a * (t : ZMod q) := fixed_r_relation C hq h1 h4'
      have eq2 : e * si = b * (t : ZMod q) := by
        have h' := fixed_r_relation C hq h1 h3'
        linear_combination h'
      have h2ne := two_ne_zero_zmod hq
      have hmem3 : zi ∈ ({z8, z8 - si, z8 + si} : Finset (ZMod q)) := by
        simp only [mem_insert, mem_singleton]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases he with rfl | rfl
        · left; have : 2 * (z8 - zi) = 0 := by linear_combination eq1 - eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · left; have : 2 * (z8 - zi) = 0 := by linear_combination eq1 - eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · right; right; have : 2 * (z8 - zi + si) = 0 := by linear_combination eq1 + eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · right; left; have : 2 * (z8 - zi - si) = 0 := by linear_combination eq1 + eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · right; right; have : 2 * (z8 - zi + si) = 0 := by linear_combination eq1 + eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · right; left; have : 2 * (z8 - zi - si) = 0 := by linear_combination eq1 + eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · left; have : 2 * (z8 - zi) = 0 := by linear_combination eq1 - eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · left; have : 2 * (z8 - zi) = 0 := by linear_combination eq1 - eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
      rw [crossAiU, mem_union, mem_union]
      exact Or.inl (Or.inl hmem3)
    · by_cases hxnr : (x : ZMod q) = -C.r
      · left
        have hxval : x = (-C.r).val := by rw [← hxnr, ZMod.val_cast_of_lt hxq]
        have htL : t ≤ Lmax (D - 7 - derLen (-C.r).val) := by
          rw [← hxval]; exact le_Lmax_of_len ht0 hlen
        rw [hxnr] at h4 hUfib
        have hsum : (z8 + zi) • C.G = (t : ZMod q) • U + (e * si) • C.R := by
          linear_combination (norm := module) h4 + h1
        have hsum' : z8 + zi = C.coord ((t : ZMod q) • U + (e * si) • C.R) := by
          rw [← hsum, C.coord_smul]
        have hmem : z8 + zi ∈ sumsNeg C D si := by
          unfold sumsNeg; rw [mem_image]
          exact ⟨(t, U, e), by simp only [mem_product, mem_Icc]; exact ⟨⟨ht0, htL⟩, hUfib, hsign e he⟩,
            hsum'.symm⟩
        rw [crossAiU, mem_union, mem_union]
        exact Or.inl (Or.inr (mem_image.mpr ⟨z8 + zi, hmem, by ring⟩))
      · right
        have c1 := cval_eq C h1 h4
        have c2 := cval_eq C h1 h3
        have hrx : C.r - (x : ZMod q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hxr)
        have hzi : cval C si x t e V / (C.r - (x : ZMod q)) = zi := by
          rw [← c2, div_eq_iff hrx]; ring
        have hz8 : (cval C si x t e U + (x : ZMod q) * zi) / C.r = z8 := by
          rw [← c1, div_eq_iff hr_ne]; ring
        have hi : (e, e, U, V) ∈ idx C (x : ZMod q) := by
          simp only [idx, mem_product]; exact ⟨hsign e he, hsign e he, hUfib, hVfib⟩
        unfold crossAiE
        rw [mem_biUnion]
        refine ⟨(x, t), hp, mem_image.mpr ⟨(e, e, U, V), hi, ?_⟩⟩
        simp only [Prod.mk.injEq]
        rw [hzi, hz8]
        exact ⟨rfl, rfl⟩
  · left
    rw [dig, ite_eq_right hv] at h3 h4
    have hΔne : yHub v - yGate v ≠ 0 := sub_ne_zero.mpr (hdiff v hv)
    have hsubG : (yHub v - yGate v) • C.G = (t : ZMod q) • (U - V) := by
      linear_combination (norm := module) h4 - h3
    have hUVne : U - V ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at hsubG
      exact hΔne (smul_gen_injective C.G_ne_zero (hsubG.trans (zero_smul _ _).symm))
    have c1 := cval_eq C h1 h4
    have hzi_formula :
        (C.r * yHub v - C.coord ((C.r * (t : ZMod q)) • U - ((x : ZMod q) * (e * si)) • C.R))
          / (x : ZMod q) = zi := by
      change (C.r * yHub v - cval C si x t e U) / (x : ZMod q) = zi
      rw [← c1, div_eq_iff hx0']; ring
    rw [crossAiU, mem_union]
    right
    rw [mem_biUnion]
    refine ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, mem_biUnion.mpr ⟨e, hsign e he, ?_⟩⟩
    by_cases hxc : x < C.c
    · rw [mem_union, mem_union]
      left; left
      rw [mem_biUnion]
      refine ⟨x, mem_Ico.mpr ⟨hx0, hxc⟩, mem_image.mpr ⟨(U, V), mem_product.mpr ⟨hUfib, hVfib⟩, ?_⟩⟩
      have ht_rec : Function.invFun (fun k : ZMod q => k • (U - V)) ((yHub v - yGate v) • C.G) =
          (t : ZMod q) := by
        rw [hsubG]
        exact Function.leftInverse_invFun (smul_gen_injective hUVne) (t : ZMod q)
      dsimp only
      rw [ht_rec, hzi_formula]
    · have hxc_ge : C.c ≤ (x : ZMod q).val := by rw [ZMod.val_cast_of_lt hxq]; omega
      have hVeq : V = -U := by
        rcases fiber_two_points C hq hxc_ge hU hV hxU hxV with rfl | rfl
        · exfalso; exact hUVne (sub_self _)
        · rfl
      have h2ne := two_ne_zero_zmod hq
      have h2t_ne : 2 * (t : ZMod q) ≠ 0 := mul_ne_zero h2ne ht0'
      have h2U_eq : (yHub v - yGate v) • C.G = (t : ZMod q) • ((2 : ZMod q) • U) := by
        rw [hVeq, sub_neg_eq_add, ← two_smul (ZMod q) U] at hsubG
        exact hsubG
      have hU_rec : ((2 * (t : ZMod q))⁻¹ * (yHub v - yGate v)) • C.G = U := by
        rw [mul_smul, h2U_eq, smul_smul, smul_smul, mul_assoc, mul_comm (t : ZMod q) 2,
          inv_mul_cancel₀ h2t_ne, one_smul]
      by_cases hdt : derLen t ≤ (D - 7) / 2
      · rw [mem_union, mem_union]
        left; right
        rw [mem_image]
        have htL : t ≤ Lmax ((D - 7) / 2) := (derLen_le_iff ht0).mp hdt
        refine ⟨t, mem_Icc.mpr ⟨ht0, htL⟩, ?_⟩
        dsimp only
        rw [hU_rec, hxU, hzi_formula]
      · have hdx : derLen x ≤ (D - 7) / 2 := by omega
        have hxL : x ≤ Lmax ((D - 7) / 2) := (derLen_le_iff hx0).mp hdx
        rw [mem_union]
        right
        rw [mem_biUnion]
        refine ⟨x, mem_filter.mpr ⟨mem_Icc.mpr ⟨hx0, hxL⟩, by omega, hxq⟩,
          mem_image.mpr ⟨U, hUfib, ?_⟩⟩
        have h2Une : (2 : ZMod q) • U ≠ 0 := by
          intro h0
          have h1' : (2⁻¹ : ZMod q) • (2 : ZMod q) • U = U := inv_smul_smul₀ h2ne U
          rw [h0, smul_zero] at h1'
          exact hU h1'.symm
        have ht_rec : Function.invFun (fun k : ZMod q => k • ((2 : ZMod q) • U))
            ((yHub v - yGate v) • C.G) = (t : ZMod q) := by
          rw [h2U_eq]
          exact Function.leftInverse_invFun (smul_gen_injective h2Une) (t : ZMod q)
        dsimp only
        rw [ht_rec, hzi_formula]

/-- **Cross-Key Predicate `A_j` (`j ≠ i`):** gate `i` verifies `Σ_i` under `A_i` at `z_i` and
`T_i` (depth `≤ D`) under `A_j` at `dig yGate v z_i`, gate `j` verifies `Σ_j` under `A_j` at
`z_j`, and Hub `D_8` verifies `T_i` under `A_i` at `dig yHub v z_8`. -/
def CrossKeyAjAccepts (D : ℕ) (si sj : ZMod q) (yHub yGate : Fin 256 → ZMod q)
    (z8 zi zj : ZMod q) : Prop :=
  ∃ (Ai Aj : E) (x t : ℕ) (v : Fin 256),
    0 < x ∧ x < q ∧ 0 < t ∧ t < q ∧ derLen x + derLen t + 7 ≤ D ∧
    ECV C.G C.xc Ai zi C.r si ∧
    ECV C.G C.xc Aj zj C.r sj ∧
    ECV C.G C.xc Aj (dig yGate v zi) (x : ZMod q) (t : ZMod q) ∧
    ECV C.G C.xc Ai (dig yHub v z8) (x : ZMod q) (t : ZMod q)

noncomputable def crossAjT1 (D : ℕ) (si sj : ZMod q) :
    Finset (ZMod q × ZMod q × ZMod q) :=
  ((univ : Finset (ZMod q)) ×ˢ Icc 1 (Lmax (D - 7 - derLen C.r.val)) ×ˢ
    signs q ×ˢ signs q ×ˢ signs q ×ˢ signs q).image (fun w =>
    let z8 := w.1; let t := w.2.1
    let a := w.2.2.1; let b := w.2.2.2.1; let e := w.2.2.2.2.1; let f := w.2.2.2.2.2
    let zi := z8 - (2⁻¹ : ZMod q) * (a * (t : ZMod q) - e * si)
    let zj := zi - (2⁻¹ : ZMod q) * (b * (t : ZMod q) - f * sj)
    (z8, zi, zj))

noncomputable def crossAjT2 (D : ℕ) (si sj : ZMod q) :
    Finset (ZMod q × ZMod q × ZMod q) :=
  ((univ : Finset (ZMod q)) ×ˢ Icc 1 (Lmax (D - 7 - derLen (-C.r).val)) ×ˢ
    C.fib (-C.r) ×ˢ C.fib (-C.r) ×ˢ signs q ×ˢ signs q).image (fun w =>
    let z8 := w.1; let t := w.2.1
    let U := w.2.2.1; let V := w.2.2.2.1; let e := w.2.2.2.2.1; let f := w.2.2.2.2.2
    let zi := C.coord ((t : ZMod q) • U + (e * si) • C.R) - z8
    let zj := C.coord ((t : ZMod q) • V + (f * sj) • C.R) - zi
    (z8, zi, zj))

noncomputable def crossAjT3 (D : ℕ) (si sj : ZMod q) :
    Finset (ZMod q × ZMod q × ZMod q) :=
  (univ : Finset (ZMod q)).biUnion fun z8 =>
    (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image fun idx4 =>
      let zi := (C.r * z8 - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)
      let zj := (C.r * zi - cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / (p.1 : ZMod q)
      (z8, zi, zj)

noncomputable def crossAjT4 (D : ℕ) (si sj : ZMod q) (yHub yGate : Fin 256 → ZMod q) :
    Finset (ZMod q × ZMod q × ZMod q) :=
  (univ : Finset (ZMod q)).biUnion fun z8 =>
    ((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
      (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image fun idx4 =>
        let zi := (C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)
        let zj := (C.r * yGate v - cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / (p.1 : ZMod q)
        (z8, zi, zj)

/-- Triple set `(z8, zi, zj)` for `CrossKeyAjAccepts`. -/
noncomputable def crossAjT (D : ℕ) (si sj : ZMod q) (yHub yGate : Fin 256 → ZMod q) :
    Finset (ZMod q × ZMod q × ZMod q) :=
  crossAjT1 C D si sj ∪ crossAjT2 C D si sj ∪ crossAjT3 C D si sj ∪ crossAjT4 C D si sj yHub yGate

theorem card_crossAjT_le (hneg : C.c ≤ (-C.r).val) (D : ℕ) (si sj : ZMod q)
    (yHub yGate : Fin 256 → ZMod q) :
    (crossAjT C D si sj yHub yGate).card
      ≤ (16 * Lmax (D - 7 - derLen C.r.val) + 16 * Lmax (D - 7 - derLen (-C.r).val) +
          256 * (16 * KD q D + 48 * JD q C.c D)) * q := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hfib_nr : (C.fib (-C.r)).card ≤ 2 := by
    have := C.card_fib (-C.r); rwa [ite_eq_right (by omega)] at this
  have h1 : (crossAjT1 C D si sj).card ≤ 16 * Lmax (D - 7 - derLen C.r.val) * q := by
    unfold crossAjT1
    refine card_image_le.trans ?_
    simp only [card_product, card_univ, ZMod.card, Nat.card_Icc, Nat.add_sub_cancel]
    have hs := card_signs_le q
    calc q * (Lmax (D - 7 - derLen C.r.val) * ((signs q).card * ((signs q).card * ((signs q).card * (signs q).card))))
        ≤ q * (Lmax (D - 7 - derLen C.r.val) * (2 * (2 * (2 * 2)))) := by gcongr
      _ = 16 * Lmax (D - 7 - derLen C.r.val) * q := by ring
  have h2 : (crossAjT2 C D si sj).card ≤ 16 * Lmax (D - 7 - derLen (-C.r).val) * q := by
    unfold crossAjT2
    refine card_image_le.trans ?_
    simp only [card_product, card_univ, ZMod.card, Nat.card_Icc, Nat.add_sub_cancel]
    have hs := card_signs_le q
    calc q * (Lmax (D - 7 - derLen (-C.r).val) * ((C.fib (-C.r)).card * ((C.fib (-C.r)).card * ((signs q).card * (signs q).card))))
        ≤ q * (Lmax (D - 7 - derLen (-C.r).val) * (2 * (2 * (2 * 2)))) := by gcongr
      _ = 16 * Lmax (D - 7 - derLen (-C.r).val) * q := by ring
  have hcard_idx_triple : ∀ (f : ℕ × ℕ → ZMod q × ZMod q × E × E → ZMod q × ZMod q × ZMod q),
      ((pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image (f p)).card
        ≤ 16 * KD q D + 48 * JD q C.c D := by
    intro f
    calc _ ≤ ∑ p ∈ pairsD q D, ((idx C (p.1 : ZMod q)).image (f p)).card := card_biUnion_le
      _ ≤ ∑ p ∈ pairsD q D, (if p.1 < C.c then 64 else 16) := by
          apply sum_le_sum; intro p hp
          have hlt : p.1 < q := (mem_pairsD.mp hp).1.2
          have h : ((idx C (p.1 : ZMod q)).image (f p)).card ≤
              if (p.1 : ZMod q).val < C.c then 64 else 16 :=
            card_image_le.trans (card_idx_le C (p.1 : ZMod q))
          rwa [ZMod.val_cast_of_lt hlt] at h
      _ = 16 * KD q D + 48 * JD q C.c D := sum_weights_pairsD q C.c D
  have h3 : (crossAjT3 C D si sj).card ≤ (16 * KD q D + 48 * JD q C.c D) * q := by
    unfold crossAjT3
    calc _ ≤ ∑ z8 : ZMod q, ((pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image _).card :=
          card_biUnion_le
      _ ≤ ∑ _z8 : ZMod q, (16 * KD q D + 48 * JD q C.c D) :=
          sum_le_sum fun z8 _ => hcard_idx_triple _
      _ = (16 * KD q D + 48 * JD q C.c D) * q := by
          rw [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm]
  have h4 : (crossAjT4 C D si sj yHub yGate).card ≤ 255 * (16 * KD q D + 48 * JD q C.c D) * q := by
    unfold crossAjT4
    calc _ ≤ ∑ z8 : ZMod q, (((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
            (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image _).card := card_biUnion_le
      _ ≤ ∑ _z8 : ZMod q, (255 * (16 * KD q D + 48 * JD q C.c D)) := by
          apply sum_le_sum; intro z8 _
          calc _ ≤ ∑ v ∈ (univ : Finset (Fin 256)).erase 1,
                ((pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image _).card := card_biUnion_le
            _ ≤ ∑ _v ∈ (univ : Finset (Fin 256)).erase 1, (16 * KD q D + 48 * JD q C.c D) :=
                sum_le_sum fun v _ => hcard_idx_triple _
            _ = 255 * (16 * KD q D + 48 * JD q C.c D) := by
                rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
      _ = 255 * (16 * KD q D + 48 * JD q C.c D) * q := by
          rw [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm]
  unfold crossAjT
  have hu1 := card_union_le (crossAjT1 C D si sj ∪ crossAjT2 C D si sj ∪ crossAjT3 C D si sj)
    (crossAjT4 C D si sj yHub yGate)
  have hu2 := card_union_le (crossAjT1 C D si sj ∪ crossAjT2 C D si sj) (crossAjT3 C D si sj)
  have hu3 := card_union_le (crossAjT1 C D si sj) (crossAjT2 C D si sj)
  have htot : 16 * Lmax (D - 7 - derLen C.r.val) * q + 16 * Lmax (D - 7 - derLen (-C.r).val) * q +
      (16 * KD q D + 48 * JD q C.c D) * q + 255 * (16 * KD q D + 48 * JD q C.c D) * q =
      (16 * Lmax (D - 7 - derLen C.r.val) + 16 * Lmax (D - 7 - derLen (-C.r).val) +
        256 * (16 * KD q D + 48 * JD q C.c D)) * q := by ring
  omega

/-- **Cross-Key Lemma 1 (`A_j`, `j ≠ i`):** every accepting triple `(z8, zi, zj)` belongs to
`crossAjT`. -/
theorem crossAj_imp (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {D : ℕ} {si sj : ZMod q} {yHub yGate : Fin 256 → ZMod q} {z8 zi zj : ZMod q}
    (h : CrossKeyAjAccepts C D si sj yHub yGate z8 zi zj) :
    (z8, zi, zj) ∈ crossAjT C D si sj yHub yGate := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨Ai, Aj, x, t, v, hx0, hxq, ht0, htq, hlen, hAi, hAj, hATg, hATh⟩ := h
  obtain ⟨e, he, h1⟩ := opening_eq C hfr hAi
  obtain ⟨f, hf, h2⟩ := opening_eq C hfr hAj
  obtain ⟨U, hU, hxU, h4⟩ := hATh.exists_point
  obtain ⟨V, hV, hxV, h3⟩ := hATg.exists_point
  have hUfib : U ∈ C.fib (x : ZMod q) := hxU ▸ C.mem_fib U hU
  have hVfib : V ∈ C.fib (x : ZMod q) := hxV ▸ C.mem_fib V hV
  have hp : (x, t) ∈ pairsD q D := mem_pairsD.mpr ⟨⟨hx0, hxq⟩, ⟨ht0, htq⟩, hlen⟩
  have hsign : ∀ g : ZMod q, (g = 1 ∨ g = -1) → g ∈ signs q := fun g hg => by
    simp only [signs, mem_insert, mem_singleton]; exact hg
  have hi : (e, f, U, V) ∈ idx C (x : ZMod q) := by
    simp only [idx, mem_product]; exact ⟨hsign e he, hsign f hf, hUfib, hVfib⟩
  have hx0' : (x : ZMod q) ≠ 0 := by
    intro h0; have := ZMod.val_cast_of_lt hxq; rw [h0, ZMod.val_zero] at this; omega
  have h2ne := two_ne_zero_zmod hq
  by_cases hv : v = 1
  · subst hv
    rw [dig, ite_eq_left rfl] at h3 h4
    by_cases hxr : (x : ZMod q) = C.r
    · have hxval : x = C.r.val := by rw [← hxr, ZMod.val_cast_of_lt hxq]
      have htL : t ≤ Lmax (D - 7 - derLen C.r.val) := by
        rw [← hxval]; exact le_Lmax_of_len ht0 hlen
      rw [hxr] at h3 h4 hxU hxV
      obtain ⟨a, ha, hUa⟩ : ∃ a : ZMod q, (a = 1 ∨ a = -1) ∧ U = a • C.R := by
        rcases hfr U hU hxU with rfl | rfl
        · exact ⟨1, Or.inl rfl, (one_smul _ _).symm⟩
        · exact ⟨-1, Or.inr rfl, (neg_one_smul _ _).symm⟩
      obtain ⟨b, hb, hVb⟩ : ∃ b : ZMod q, (b = 1 ∨ b = -1) ∧ V = b • C.R := by
        rcases hfr V hV hxV with rfl | rfl
        · exact ⟨1, Or.inl rfl, (one_smul _ _).symm⟩
        · exact ⟨-1, Or.inr rfl, (neg_one_smul _ _).symm⟩
      have h4' : z8 • C.G + C.r • Ai = (a * (t : ZMod q)) • C.R := by
        rw [h4, hUa, smul_smul, mul_comm]
      have h3' : zi • C.G + C.r • Aj = (b * (t : ZMod q)) • C.R := by
        rw [h3, hVb, smul_smul, mul_comm]
      have eq1 : 2 * (z8 - zi) = a * (t : ZMod q) - e * si := by
        have := fixed_r_relation C hq h1 h4'; linear_combination this
      have eq2 : 2 * (zi - zj) = b * (t : ZMod q) - f * sj := by
        have := fixed_r_relation C hq h2 h3'; linear_combination this
      have hzi : z8 - (2⁻¹ : ZMod q) * (a * (t : ZMod q) - e * si) = zi := by
        rw [← eq1, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]; ring
      have hzj : zi - (2⁻¹ : ZMod q) * (b * (t : ZMod q) - f * sj) = zj := by
        rw [← eq2, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]; ring
      rw [crossAjT, mem_union, mem_union, mem_union]
      left; left; left
      unfold crossAjT1
      rw [mem_image]
      refine ⟨(z8, t, a, b, e, f), by
        simp only [mem_product, mem_univ, mem_Icc, true_and]
        exact ⟨⟨ht0, htL⟩, hsign a ha, hsign b hb, hsign e he, hsign f hf⟩, ?_⟩
      simp only [Prod.mk.injEq]
      rw [hzi, hzj]; exact ⟨trivial, rfl, rfl⟩
    · by_cases hxnr : (x : ZMod q) = -C.r
      · have hxval : x = (-C.r).val := by rw [← hxnr, ZMod.val_cast_of_lt hxq]
        have htL : t ≤ Lmax (D - 7 - derLen (-C.r).val) := by
          rw [← hxval]; exact le_Lmax_of_len ht0 hlen
        rw [hxnr] at h3 h4 hUfib hVfib
        have hsum1 : (z8 + zi) • C.G = (t : ZMod q) • U + (e * si) • C.R := by
          linear_combination (norm := module) h4 + h1
        have hsum2 : (zi + zj) • C.G = (t : ZMod q) • V + (f * sj) • C.R := by
          linear_combination (norm := module) h3 + h2
        have hc1 : C.coord ((t : ZMod q) • U + (e * si) • C.R) = z8 + zi := by
          rw [← hsum1, C.coord_smul]
        have hc2 : C.coord ((t : ZMod q) • V + (f * sj) • C.R) = zi + zj := by
          rw [← hsum2, C.coord_smul]
        rw [crossAjT, mem_union, mem_union, mem_union]
        left; left; right
        unfold crossAjT2
        rw [mem_image]
        refine ⟨(z8, t, U, V, e, f), by
          simp only [mem_product, mem_univ, mem_Icc, true_and]
          exact ⟨⟨ht0, htL⟩, hUfib, hVfib, hsign e he, hsign f hf⟩, ?_⟩
        simp only [Prod.mk.injEq]
        rw [hc1, hc2]; exact ⟨trivial, by ring, by ring⟩
      · have c1 := cval_eq C h1 h4
        have c2 := cval_eq C h2 h3
        have hzi : (C.r * z8 - cval C si x t e U) / (x : ZMod q) = zi := by
          rw [← c1, div_eq_iff hx0']; ring
        have hzj : (C.r * zi - cval C sj x t f V) / (x : ZMod q) = zj := by
          rw [← c2, div_eq_iff hx0']; ring
        rw [crossAjT, mem_union, mem_union]
        left; right
        unfold crossAjT3
        rw [mem_biUnion]
        refine ⟨z8, mem_univ _, mem_biUnion.mpr ⟨(x, t), hp, mem_image.mpr ⟨(e, f, U, V), hi, ?_⟩⟩⟩
        simp only [Prod.mk.injEq]
        rw [hzi, hzj]; exact ⟨trivial, rfl, rfl⟩
  · rw [dig, ite_eq_right hv] at h3 h4
    have c1 := cval_eq C h1 h4
    have c2 := cval_eq C h2 h3
    have hzi : (C.r * yHub v - cval C si x t e U) / (x : ZMod q) = zi := by
      rw [← c1, div_eq_iff hx0']; ring
    have hzj : (C.r * yGate v - cval C sj x t f V) / (x : ZMod q) = zj := by
      rw [← c2, div_eq_iff hx0']; ring
    rw [crossAjT, mem_union]
    right
    unfold crossAjT4
    rw [mem_biUnion]
    refine ⟨z8, mem_univ _, mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩,
      mem_biUnion.mpr ⟨(x, t), hp, mem_image.mpr ⟨(e, f, U, V), hi, ?_⟩⟩⟩⟩
    simp only [Prod.mk.injEq]
    rw [hzi, hzj]; exact ⟨trivial, rfl, rfl⟩

open scoped Classical in
/-- Lifting a 3-variable triple set `T ⊆ ZMod q × ZMod q × ZMod q` on coordinates `(8, i, j)`
(`j ≠ i`) to `Fin 9 → ZMod q` gives at most `T.card * q ^ 6` vectors. -/
theorem card_star_triple_lift {i j : Fin 8} (hij : j ≠ i)
    (T : Finset (ZMod q × ZMod q × ZMod q)) :
    (univ.filter fun z : Fin 9 → ZMod q =>
      (z (Fin.last 8), z i.castSucc, z j.castSucc) ∈ T).card
      ≤ T.card * q ^ 6 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun z : Fin 9 → ZMod q =>
    (z (Fin.last 8), z i.castSucc, z j.castSucc) ∈ T
  let box : (ZMod q × ZMod q × ZMod q) → Fin 8 → Finset (ZMod q) := fun t m =>
    if m = i then {t.2.1} else if m = j then {t.2.2} else univ
  have hsub : S ⊆ T.biUnion fun t => (Fintype.piFinset (box t)).image (unsplitStar t.1) := by
    intro z hz
    have ht := (mem_filter.mp hz).2
    rw [mem_biUnion]
    refine ⟨(z (Fin.last 8), z i.castSucc, z j.castSucc), ht,
      mem_image.mpr ⟨fun m => z m.castSucc, ?_, unsplitStar_eq z⟩⟩
    rw [Fintype.mem_piFinset]
    intro m; dsimp only [box]
    split_ifs with h1 h2
    · subst h1; exact mem_singleton_self _
    · subst h2; exact mem_singleton_self _
    · exact mem_univ _
  have hbox : ∀ t : ZMod q × ZMod q × ZMod q, (Fintype.piFinset (box t)).card = q ^ 6 := by
    intro t
    rw [Fintype.card_piFinset]
    have hcard_m : ∀ m : Fin 8, (box t m).card = if m ≠ i ∧ m ≠ j then q else 1 := by
      intro m; dsimp only [box]
      by_cases h1 : m = i
      · subst h1; simp
      · by_cases h2 : m = j
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hcard_m]
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    have hfc : (univ.filter fun m : Fin 8 => m ≠ i ∧ m ≠ j).card = 6 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    exact hfc
  calc S.card
      ≤ ∑ t ∈ T, ((Fintype.piFinset (box t)).image (unsplitStar t.1)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _t ∈ T, q ^ 6 := sum_le_sum fun t _ => card_image_le.trans (le_of_eq (hbox t))
    _ = T.card * q ^ 6 := by rw [sum_const, smul_eq_mul]

end CrossKeyLemma1

/-! ### Section 4: Unconditional All-16-Key Secp256k1 Density Bound for `tags-80-v2` -/

section AllKeysSecp80

/-- Target pubkey slot picked by `OP_SIZE OP_PICK` at a gate of `tags-80-v2`. -/
inductive TagV2PkSlot where
  | a (j : Fin 8)
  | b (j : Fin 8)
  deriving DecidableEq, Repr

/-- Bottom-indexed position of `slot` in `tagV2BelowAfterPick`. -/
def TagV2PkSlot.pos : TagV2PkSlot → ℕ
  | .a j => tagV2PosA j
  | .b j => tagV2PosB j

/-- Exact `OP_SIZE OP_PICK` depth of `slot` at gate `i` under window profile `limits`. -/
def tagV2SlotDepth (limits : Fin 8 → ℕ) (i : Fin 8) (slot : TagV2PkSlot) : ℕ :=
  limits i + tagV2PosB i - slot.pos

theorem tagV2SlotDepth_self (limits : Fin 8 → ℕ) (i : Fin 8) :
    tagV2SlotDepth limits i (.b i) = limits i := by
  simp [tagV2SlotDepth, TagV2PkSlot.pos]

/-- Exact peeling permutation `π = ![7, 4, 6, 5, 3, 2, 1, 0]` for the unconditional all-16-key
bound on `tags-80-v2`. -/
def tagV2AllKeysPerm : Fin 8 ≃ Fin 8 where
  toFun := ![7, 4, 6, 5, 3, 2, 1, 0]
  invFun := ![7, 6, 5, 4, 1, 3, 2, 0]
  left_inv := by decide
  right_inv := by decide

/-- Exact secp256k1 `256 * (16 KD + 48 JD)` count at byte limit `D`. -/
def genOtherSecp (D : ℕ) : ℕ :=
  256 * (16 * PQSB.KDc PQSB.secpQ D + 48 * PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) D)

/-- Per-gate uniform-per-`z_8` upper bound `U_i` (summing matched `x = ±r`, reachable `B_j`
`x = ±r`, and `A_i` `x = ±r` and `v ≠ 1`) at `tagV2D80`. -/
def tagV2AllKeysU (i : Fin 8) : ℕ :=
  let diA := tagV2SlotDepth tagV2D80 i (.a i)
  4 * PQSB.Lmax (tagV2D80 i - 28) +
  4 * PQSB.Lmax (tagV2D80 i - 40) +
  (3 + 4 * PQSB.Lmax (diA - 40) +
    255 * 2 * (16 * (PQSB.secpP - PQSB.secpQ) + 3 * PQSB.Lmax ((diA - 7) / 2))) +
  ∑ j : Fin 8,
    if j ≠ i ∧ tagV2SlotDepth tagV2D80 i (.b j) ≤ 63 then
      8 + 4 * PQSB.Lmax (tagV2SlotDepth tagV2D80 i (.b j) - 40)
    else 0

/-- Per-gate non-uniform pair upper bound `E_i` (summing matched `excGen ∪ excOther`,
`A_i` `v = 1, x ∉ {±r}`, and reachable `B_j` `crossBE`) at `tagV2D80`. -/
def tagV2AllKeysE (i : Fin 8) : ℕ :=
  let diA := tagV2SlotDepth tagV2D80 i (.a i)
  genOtherSecp (tagV2D80 i) +
  (16 * PQSB.KDc PQSB.secpQ diA + 48 * PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) diA) +
  ∑ j : Fin 8,
    if j ≠ i ∧ tagV2SlotDepth tagV2D80 i (.b j) ≤ 63 then
      genOtherSecp (tagV2SlotDepth tagV2D80 i (.b j))
    else 0

/-- Total 3-variable cross-key `A_j` (`j ≠ i`) numerator across all 56 pairs `(i, j)`. -/
def tagV2AllKeysT : ℕ :=
  ∑ i : Fin 8, ∑ j : Fin 8,
    if j ≠ i then
      let d := tagV2SlotDepth tagV2D80 i (.a j)
      (16 * PQSB.Lmax (d - 28) + 16 * PQSB.Lmax (d - 40) + genOtherSecp d) * PQSB.secpQ ^ 7
    else 0

/-- Total unconditional all-16-key secp256k1 numerator for `tags-80-v2` (`μ = 1`), peeling in
order `![7, 4, 6, 5, 3, 2, 1, 0]`. -/
def tagV2AllKeysNum : ℕ :=
  PQSB.secpQ * (∏ i : Fin 8, tagV2AllKeysU i) +
  (∑ k : Fin 8,
    (∏ m : Fin 8, if m < k then tagV2AllKeysU (tagV2AllKeysPerm m) else 1) *
    tagV2AllKeysE (tagV2AllKeysPerm k) * PQSB.secpQ ^ (7 - k.val)) +
  tagV2AllKeysT

set_option maxRecDepth 200000 in
/-- **Kernel-checked unconditional all-16-key density bound for `tags-80-v2` (`μ = 1`):**
`α^1000 * 2^79725 < 1` (i.e., `α < 2^(-79.725)`, covering ALL 16 pubkeys `{A_0..7, B_0..7}` at
every gate and ALL 256 sighash bytes with zero random-oracle assumptions on `v ≠ 1`). -/
theorem tagV2AllKeys_target_80 :
    tagV2AllKeysNum ^ 1000 * 2 ^ 79725 < (PQSB.secpQ ^ 9) ^ 1000 := by decide +kernel

/-- Gate `i` accepts under `slot : TagV2PkSlot` at depth `tagV2SlotDepth limits i slot` (`≤ 63`). -/
def StarGateAllKeysAccepts {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 8 → ℕ) (s : Fin N → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (f : Fin 8 → Fin N) (i : Fin 8) (slot : TagV2PkSlot) (z : Fin 9 → ZMod q) : Prop :=
  tagV2SlotDepth limits i slot ≤ 63 ∧
  match slot with
  | .b j =>
    if j = i then
      RelaxedAccepts C (limits i) (s (f i)) yHub (yGate i) (z (Fin.last 8)) (z i.castSucc)
    else
      CrossKeyBAccepts C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub (yGate i)
        (z (Fin.last 8)) (z i.castSucc)
  | .a j =>
    if j = i then
      CrossKeyAiAccepts C (tagV2SlotDepth limits i (.a i)) (s (f i)) yHub (yGate i)
        (z (Fin.last 8)) (z i.castSucc)
    else
      CrossKeyAjAccepts C (tagV2SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (yGate i)
        (z (Fin.last 8)) (z i.castSucc) (z j.castSucc)

/-- All-16-key acceptance predicate on `z : Fin 9 → ZMod q` for a fixed arrangement `f`. -/
def StarAllKeysForF {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 8 → ℕ) (s : Fin N → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (f : Fin 8 → Fin N) (z : Fin 9 → ZMod q) : Prop :=
  ∃ pkSlot : Fin 8 → TagV2PkSlot,
    ∀ i : Fin 8, StarGateAllKeysAccepts C limits s yHub yGate f i (pkSlot i) z

/-- All-16-key acceptance predicate on `z : Fin 9 → ZMod q` across all valid arrangements
`(f, g)` of `(G, Tg)`. -/
def StarAllKeysEvent {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 8 → ℕ) (s : Fin N → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (G Tg : Finset (Fin N)) (z : Fin 9 → ZMod q) : Prop :=
  ∃ f : Fin 8 → Fin N, ∃ g : Fin 4 → Fin N,
    PQSB.IsTagV2Arrangement N G Tg f g ∧ StarAllKeysForF C limits s yHub yGate f z

open scoped Classical in
/-- Polymorphic union bound over valid `Opt2212f` opening orders `f : Fin 8 → Fin N`. -/
theorem card_star_validF_biUnion {N q : ℕ} [Fact q.Prime]
    (G Tg : Finset (Fin N))
    (Ev : (Fin 9 → ZMod q) → Prop) [DecidablePred Ev]
    (P : (Fin 8 → Fin N) → (Fin 9 → ZMod q) → Prop) [∀ f, DecidablePred (P f)]
    (hEv : ∀ z, Ev z → ∃ f : Fin 8 → Fin N, ∃ g : Fin 4 → Fin N,
      PQSB.IsTagV2Arrangement N G Tg f g ∧ P f z)
    (B : ℕ)
    (hB : ∀ f : Fin 8 → Fin N, (∃ g : Fin 4 → Fin N, PQSB.IsTagV2Arrangement N G Tg f g) →
      (univ.filter (P f)).card ≤ B) :
    (univ.filter Ev).card ≤ PQSB.tagV2ArrangementCount N G Tg * B := by
  let validF : Finset (Fin 8 → Fin N) :=
    univ.filter fun f : Fin 8 → Fin N => ∃ g : Fin 4 → Fin N, PQSB.IsTagV2Arrangement N G Tg f g
  have hsub : univ.filter Ev ⊆ validF.biUnion fun f => univ.filter (P f) := by
    intro z hz
    obtain ⟨f, g, hfg, hp⟩ := hEv z (mem_filter.mp hz).2
    rw [mem_biUnion]
    exact ⟨f, mem_filter.mpr ⟨mem_univ _, g, hfg⟩, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  have hcard : validF.card = PQSB.tagV2ArrangementCount N G Tg := by
    rw [← PQSB.tagV2OrderCount_eq G Tg]
    unfold PQSB.tagV2OrderCount validF
    congr 1
  calc _ ≤ ∑ f ∈ validF, (univ.filter (P f)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _f ∈ validF, B := sum_le_sum fun f hf => hB f (mem_filter.mp hf).2
    _ = validF.card * B := by rw [sum_const, smul_eq_mul]
    _ = PQSB.tagV2ArrangementCount N G Tg * B := by rw [hcard]

open scoped Classical in
/-- Polymorphic matched-key star bound over any prime `q` and pool size `N`. -/
theorem star_matched_gen {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) (limits : Fin 8 → ℕ)
    (hL : ∀ i, 2 * Lmax (limits i - 7 - derLen C.r.val) < q)
    (π : Fin 8 ≃ Fin 8)
    (s : Fin N → ZMod q) (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin 9 → ZMod q =>
      ∃ f : Fin 8 → Fin N, ∃ g : Fin 4 → Fin N,
        PQSB.IsTagV2Arrangement N G Tg f g ∧
        ∀ i : Fin 8, RelaxedAccepts C (limits i) (s (f i)) yHub (yGate i)
          (z (Fin.last 8)) (z i.castSucc)).card
      ≤ PQSB.tagV2ArrangementCount N G Tg *
        (q * (∏ i : Fin 8, 4 * Lmax (limits i - 7 - derLen C.r.val)) +
          ∑ k : Fin 8,
            (∏ m : Fin 8, if m < k then 4 * Lmax (limits (π m) - 7 - derLen C.r.val) else 1) *
            excCount C (limits (π k)) * q ^ (7 - k.val)) :=
  card_star_validF_biUnion G Tg
    (fun z => ∃ f : Fin 8 → Fin N, ∃ g : Fin 4 → Fin N,
      PQSB.IsTagV2Arrangement N G Tg f g ∧
      ∀ i : Fin 8, RelaxedAccepts C (limits i) (s (f i)) yHub (yGate i)
        (z (Fin.last 8)) (z i.castSucc))
    (fun f z => ∀ i : Fin 8, RelaxedAccepts C (limits i) (s (f i)) yHub (yGate i)
      (z (Fin.last 8)) (z i.castSucc))
    (fun _ h => h) _
    (fun f _ => star_matched_fixed_f C hq hfr hneg limits hL π s yHub yGate f)

/-- Polymorphic per-gate uniform upper bound for `star_allkeys_gen`. -/
def starAllKeysUGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  let diA := tagV2SlotDepth limits i (.a i)
  4 * PQSB.Lmax (limits i - 7 - derLen C.r.val) +
  4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) +
  (3 + 4 * PQSB.Lmax (diA - 7 - derLen (-C.r).val) +
    255 * 2 * (16 * C.c + 3 * PQSB.Lmax ((diA - 7) / 2))) +
  ∑ j : Fin 8,
    if j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63 then
      8 + 4 * PQSB.Lmax (tagV2SlotDepth limits i (.b j) - 7 - derLen (-C.r).val)
    else 0

/-- Polymorphic per-gate non-uniform pair upper bound for `star_allkeys_gen`. -/
def starAllKeysEGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  let diA := tagV2SlotDepth limits i (.a i)
  256 * (16 * PQSB.KD q (limits i) + 48 * PQSB.JD q C.c (limits i)) +
  (16 * PQSB.KD q diA + 48 * PQSB.JD q C.c diA) +
  ∑ j : Fin 8,
    if j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63 then
      256 * (16 * PQSB.KD q (tagV2SlotDepth limits i (.b j)) +
        48 * PQSB.JD q C.c (tagV2SlotDepth limits i (.b j)))
    else 0

/-- Polymorphic 3-variable cross-key `A_j` (`j ≠ i`) numerator for `star_allkeys_gen`. -/
def starAllKeysTGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 8 → ℕ) : ℕ :=
  ∑ i : Fin 8, ∑ j : Fin 8,
    if j ≠ i then
      let d := tagV2SlotDepth limits i (.a j)
      (16 * PQSB.Lmax (d - 7 - derLen C.r.val) + 16 * PQSB.Lmax (d - 7 - derLen (-C.r).val) +
        256 * (16 * PQSB.KD q d + 48 * PQSB.JD q C.c d)) * q ^ 7
    else 0

open scoped Classical in
/-- Polymorphic all-16-key star bound over any prime `q` and pool size `N`. -/
theorem star_allkeys_gen {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) (limits : Fin 8 → ℕ)
    (hL : ∀ i : Fin 8, 2 * PQSB.Lmax (limits i - 7 - derLen C.r.val) < q)
    (π : Fin 8 ≃ Fin 8)
    (s : Fin N → ZMod q)
    (hs_dist : ∀ a b : Fin N, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (G Tg : Finset (Fin N)) :
    (univ.filter (StarAllKeysEvent C limits s yHub yGate G Tg)).card
      ≤ PQSB.tagV2ArrangementCount N G Tg *
        (q * (∏ i : Fin 8, starAllKeysUGen C limits i) +
          (∑ k : Fin 8,
            (∏ m : Fin 8, if m < k then starAllKeysUGen C limits (π m) else 1) *
            starAllKeysEGen C limits (π k) * q ^ (7 - k.val)) +
          starAllKeysTGen C limits) := by
  have hperF : ∀ f : Fin 8 → Fin N,
      (∃ g : Fin 4 → Fin N, PQSB.IsTagV2Arrangement N G Tg f g) →
      (univ.filter (StarAllKeysForF C limits s yHub yGate f)).card ≤
        q * (∏ i : Fin 8, starAllKeysUGen C limits i) +
          (∑ k : Fin 8,
            (∏ m : Fin 8, if m < k then starAllKeysUGen C limits (π m) else 1) *
            starAllKeysEGen C limits (π k) * q ^ (7 - k.val)) +
          starAllKeysTGen C limits := by
    intro f hf
    obtain ⟨g, hinj, -⟩ := hf
    let U : Fin 8 → ZMod q → Finset (ZMod q) := fun i z8 =>
      starMatchedU (PQSB.Lmax (limits i - 7 - derLen C.r.val)) (s (f i)) z8 ∪
      ((sumsNeg C (limits i) (s (f i))).image fun sm => sm - z8) ∪
      crossAiU C (tagV2SlotDepth limits i (.a i)) (s (f i)) yHub (yGate i) z8 ∪
      ((univ.filter fun j : Fin 8 => j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63).biUnion
        fun j => crossBU C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z8)
    let E2 : Fin 8 → Finset (ZMod q × ZMod q) := fun i =>
      (excGen C (limits i) (s (f i)) ∪ excOther C (limits i) (s (f i)) yHub (yGate i)) ∪
      crossAiE C (tagV2SlotDepth limits i (.a i)) (s (f i)) ∪
      ((univ.filter fun j : Fin 8 => j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63).biUnion
        fun j => crossBE C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub (yGate i))
    let S2 := univ.filter fun z : Fin 9 → ZMod q =>
      ∀ i : Fin 8, z i.castSucc ∈ U i (z (Fin.last 8)) ∨
        (z (Fin.last 8), z i.castSucc) ∈ E2 i
    let SAj := (univ : Finset (Fin 8)).biUnion fun i =>
      (univ.filter fun j : Fin 8 => j ≠ i).biUnion fun j =>
        univ.filter fun z : Fin 9 → ZMod q =>
          (z (Fin.last 8), z i.castSucc, z j.castSucc) ∈
            crossAjT C (tagV2SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (yGate i)
    have hsplit : univ.filter (StarAllKeysForF C limits s yHub yGate f) ⊆ S2 ∪ SAj := by
      intro z hz
      obtain ⟨pkSlot, hacc⟩ := (mem_filter.mp hz).2
      rw [mem_union]
      by_cases hAj : ∃ i j : Fin 8, j ≠ i ∧ pkSlot i = .a j
      · right
        obtain ⟨i, j, hij, hslot⟩ := hAj
        have hi := hacc i
        rw [hslot] at hi
        dsimp only [StarGateAllKeysAccepts] at hi
        rw [ite_eq_right hij] at hi
        rw [mem_biUnion]
        refine ⟨i, mem_univ _, mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩,
          mem_filter.mpr ⟨mem_univ _, crossAj_imp C hq hfr hi.2⟩⟩⟩
      · left
        push Not at hAj
        rw [mem_filter]
        refine ⟨mem_univ _, fun i => ?_⟩
        obtain ⟨hdep, hpred⟩ := hacc i
        cases hslot : pkSlot i with
        | a j =>
          have hji : j = i := by
            by_contra hne; exact hAj i j hne hslot
          subst j
          rw [hslot] at hpred
          dsimp only at hpred
          rw [ite_eq_left rfl] at hpred
          rcases crossAi_imp C hq hfr (hdiff i) hpred with hu | he'
          · left; dsimp only [U]; rw [mem_union, mem_union]; exact Or.inl (Or.inr hu)
          · right; dsimp only [E2]; rw [mem_union, mem_union]; exact Or.inl (Or.inr he')
        | b j =>
          rw [hslot] at hdep hpred
          dsimp only at hpred
          by_cases hji : j = i
          · subst j
            rw [ite_eq_left rfl] at hpred
            rcases relaxed_imp C hq hfr (hL i) hpred with hd | he'
            · left; dsimp only [U]
              rw [mem_union, mem_union, mem_union]
              exact Or.inl (Or.inl (Or.inl (mem_starMatchedU_of_distPred hq (hL i) hd)))
            · unfold excSet at he'
              rw [mem_union] at he'
              rcases he' with hneg_m | hgo
              · left
                unfold excNeg at hneg_m
                obtain ⟨⟨sm, z1'⟩, hsm, heq_pair⟩ := mem_image.mp hneg_m
                obtain ⟨hsm', -⟩ := mem_product.mp hsm
                simp only [Prod.mk.injEq] at heq_pair
                have hzi_eq : sm - z (Fin.last 8) = z i.castSucc := by
                  rw [← heq_pair.1, ← heq_pair.2]; ring
                dsimp only [U]
                rw [mem_union, mem_union, mem_union]
                exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨sm, hsm', hzi_eq⟩)))
              · right
                dsimp only [E2]
                rw [mem_union, mem_union]
                exact Or.inl (Or.inl hgo)
          · rw [ite_eq_right hji] at hpred
            have hne_f : f i ≠ f j := fun heq => hji (hinj heq).symm
            obtain ⟨hne1, hne2⟩ := hs_dist (f i) (f j) hne_f
            rcases crossB_imp C hq hfr hne1 hne2 hpred with hu | he'
            · left; dsimp only [U]; rw [mem_union]
              exact Or.inr (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hji, hdep⟩, hu⟩)
            · right; dsimp only [E2]; rw [mem_union]
              exact Or.inr (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hji, hdep⟩, he'⟩)
    have hU_card : ∀ i z8, (U i z8).card ≤ starAllKeysUGen C limits i := by
      intro i z8
      dsimp only [U]
      have h1 : (starMatchedU (PQSB.Lmax (limits i - 7 - derLen C.r.val)) (s (f i)) z8).card
          ≤ 4 * PQSB.Lmax (limits i - 7 - derLen C.r.val) :=
        card_starMatchedU_le _ _ _
      have h2 : (((sumsNeg C (limits i) (s (f i))).image fun sm => sm - z8)).card
          ≤ 4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) := by
        have hfib_nr : (C.fib (-C.r)).card ≤ 2 := by
          have := C.card_fib (-C.r); rwa [ite_eq_right (by omega)] at this
        refine card_image_le.trans ?_
        unfold sumsNeg
        refine card_image_le.trans ?_
        rw [card_product, card_product, Nat.card_Icc, Nat.add_sub_cancel]
        calc PQSB.Lmax (limits i - 7 - derLen (-C.r).val) * ((C.fib (-C.r)).card * (signs q).card)
            ≤ PQSB.Lmax (limits i - 7 - derLen (-C.r).val) * (2 * 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hfib_nr (card_signs_le _))
          _ = 4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) := by ring
      have h3 := card_crossAiU_le C hneg (tagV2SlotDepth limits i (.a i)) (s (f i)) yHub (yGate i) z8
      have h4 : ((univ.filter fun j : Fin 8 => j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63).biUnion
            fun j => crossBU C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z8).card
          ≤ ∑ j : Fin 8,
              if j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63 then
                8 + 4 * PQSB.Lmax (tagV2SlotDepth limits i (.b j) - 7 - derLen (-C.r).val)
              else 0 := by
        rw [← Finset.sum_filter]
        exact card_biUnion_le.trans (sum_le_sum fun j _ =>
          card_crossBU_le C hneg (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z8)
      unfold starAllKeysUGen
      exact (card_union_le _ _).trans
        (Nat.add_le_add
          ((card_union_le _ _).trans
            (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3))
          h4)
    have hE_card : ∀ i, (E2 i).card ≤ starAllKeysEGen C limits i := by
      intro i
      dsimp only [E2]
      have h1 : (excGen C (limits i) (s (f i)) ∪ excOther C (limits i) (s (f i)) yHub (yGate i)).card
          ≤ 256 * (16 * PQSB.KD q (limits i) + 48 * PQSB.JD q C.c (limits i)) := by
        have ha := card_excGen_le C (limits i) (s (f i))
        have hb := card_excOther_le C (limits i) (s (f i)) yHub (yGate i)
        exact (card_union_le _ _).trans (by omega)
      have h2 := card_crossAiE_le C (tagV2SlotDepth limits i (.a i)) (s (f i))
      have h3 : ((univ.filter fun j : Fin 8 => j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63).biUnion
            fun j => crossBE C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub (yGate i)).card
          ≤ ∑ j : Fin 8,
              if j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63 then
                256 * (16 * PQSB.KD q (tagV2SlotDepth limits i (.b j)) +
                  48 * PQSB.JD q C.c (tagV2SlotDepth limits i (.b j)))
              else 0 := by
        rw [← Finset.sum_filter]
        exact card_biUnion_le.trans (sum_le_sum fun j _ =>
          card_crossBE_le C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub (yGate i))
      unfold starAllKeysEGen
      exact (card_union_le _ _).trans
        (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)
    have hSAj_card : SAj.card ≤ starAllKeysTGen C limits := by
      unfold SAj starAllKeysTGen
      refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
      rw [← Finset.sum_filter]
      refine card_biUnion_le.trans (sum_le_sum fun j hj => ?_)
      have hij : j ≠ i := (mem_filter.mp hj).2
      have h1 := card_star_triple_lift hij
        (crossAjT C (tagV2SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (yGate i))
      have h2 := card_crossAjT_le C hneg (tagV2SlotDepth limits i (.a j))
        (s (f i)) (s (f j)) yHub (yGate i)
      have hmul := Nat.mul_le_mul_right (q ^ 6) h2
      calc _ ≤ (crossAjT C (tagV2SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (yGate i)).card *
              q ^ 6 := h1
        _ ≤ _ := hmul
        _ = (16 * PQSB.Lmax (tagV2SlotDepth limits i (.a j) - 7 - derLen C.r.val) +
              16 * PQSB.Lmax (tagV2SlotDepth limits i (.a j) - 7 - derLen (-C.r).val) +
              256 * (16 * PQSB.KD q (tagV2SlotDepth limits i (.a j)) +
                48 * PQSB.JD q C.c (tagV2SlotDepth limits i (.a j)))) * q ^ 7 := by ring
    have hS2_card := star_peel_bound π U E2 (starAllKeysUGen C limits) (starAllKeysEGen C limits)
      hU_card hE_card
    exact (card_le_card hsplit).trans ((card_union_le _ _).trans (Nat.add_le_add hS2_card hSAj_card))
  exact card_star_validF_biUnion G Tg (StarAllKeysEvent C limits s yHub yGate G Tg)
    (StarAllKeysForF C limits s yHub yGate) (fun _ h => h) _ hperF

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **Matched-key star-topology secp256k1 density bound for `tags-80-v2`:**
for any `μ ≤ 1` disclosure `(G, Tg)` on a 114-commitment bank, the canonical digest vectors
`z : Fin 9 → ZMod secpQ` admitting a matched-key star arrangement have cardinality at most
`arrNum 1 tagsV2D80Sorted`, hence `α^1000 * 2^79999 < 1` (`α < 2^(-79.999)`). -/
theorem star_matched_tags80v2_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 114 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 8 → Fin 256 → ZMod PQSB.secpQ)
    (G Tg : Finset (Fin 114)) (hA : PQSB.tagV2ArrangementCount 114 G Tg ≤ 1) :
    (univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
      ∃ f : Fin 8 → Fin 114, ∃ g : Fin 4 → Fin 114,
        PQSB.IsTagV2Arrangement 114 G Tg f g ∧
        ∀ i : Fin 8, RelaxedAccepts C (tagV2D80 i) (s (f i)) yHub (yGate i)
          (z (Fin.last 8)) (z i.castSucc)).card
      ≤ PQSB.arrNum 1 PQSB.tagsV2D80Sorted := by
  have hfr := C.fiber_r PQSB.secpQ_ne_two (by rw [hc, hr]; exact PQSB.secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, PQSB.neg_r_val C hr]; exact PQSB.secpR_ge.2
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hD59 : ∀ i : Fin 8, tagV2D80 i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i, 2 * Lmax (tagV2D80 i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [hr, PQSB.derLen_secpR, he]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star_matched_gen C PQSB.secpQ_ne_two hfr hneg tagV2D80 hL tagV2SortedPerm s yHub yGate G Tg
  refine h1.trans ?_
  have h2 : PQSB.tagV2ArrangementCount 114 G Tg *
      (PQSB.secpQ * (∏ i : Fin 8, 4 * Lmax (tagV2D80 i - 7 - derLen C.r.val)) +
        ∑ k : Fin 8,
          (∏ m : Fin 8, if m < k then 4 * Lmax (tagV2D80 (tagV2SortedPerm m) - 7 - derLen C.r.val) else 1) *
          excCount C (tagV2D80 (tagV2SortedPerm k)) * PQSB.secpQ ^ (7 - k.val))
      ≤ 1 * PQSB.arrNum 1 PQSB.tagsV2D80Sorted := by
    apply Nat.mul_le_mul hA
    simp only [hr, PQSB.derLen_secpR, he, PQSB.excCount_secp C hr hc, tagV2D80_comp_sortedPerm]
    have hprod_eq : (∏ i : Fin 8, 4 * Lmax (tagV2D80 i - 28)) =
        ∏ k : Fin 8, 4 * Lmax (PQSB.tagsV2D80Sorted k - 28) :=
      (Fintype.prod_equiv tagV2SortedPerm
        (fun k => 4 * Lmax (PQSB.tagsV2D80Sorted k - 28))
        (fun i => 4 * Lmax (tagV2D80 i - 28))
        (fun k => by rw [tagV2D80_comp_sortedPerm])).symm
    rw [hprod_eq]
    unfold PQSB.arrNum PQSB.arrMain PQSB.arrExc
    apply Nat.add_le_add
    · rw [one_mul, mul_comm]
    · apply Finset.sum_le_sum
      intro k _
      have hdesc : 1 ≤ Nat.descFactorial 8 (k.val + 1) := by fin_cases k <;> decide
      have h1' : (∏ m : Fin 8, if m < k then 4 * Lmax (PQSB.tagsV2D80Sorted m - 28) else 1) *
            PQSB.excNum (PQSB.tagsV2D80Sorted k) * PQSB.secpQ ^ (7 - k.val)
          = 1 * (∏ m : Fin 8, if m < k then 4 * Lmax (PQSB.tagsV2D80Sorted m - 28) else 1) *
            PQSB.excNum (PQSB.tagsV2D80Sorted k) * PQSB.secpQ ^ (7 - k.val) := by ring
      rw [h1']
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdesc))
  simpa using h2

open scoped Classical in
/-- **Unconditional all-16-key secp256k1 density bound for `tags-80-v2`:**
for any `μ ≤ 1` disclosure `(G, Tg)` on a 114-commitment bank, distinct low-S scalars
(`∀ a b, a ≠ b → s a ≠ s b ∧ s a ≠ -s b`), and distinct non-`0x01` hub/gate digests
(`∀ i, ∀ v ≠ 1, yHub v ≠ yGate i v`), the set of canonical `SIGHASH_ALL` digest vectors
`z : Fin 9 → ZMod secpQ` admitting ANY slot assignment `pkSlot : Fin 8 → TagV2PkSlot` has
cardinality at most `tagV2AllKeysNum`, hence `α^1000 * 2^79725 < 1` (`α < 2^(-79.725)`). -/
theorem star_allkeys_tags80v2_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 114 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 114, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 8 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (G Tg : Finset (Fin 114)) (hA : PQSB.tagV2ArrangementCount 114 G Tg ≤ 1) :
    (univ.filter (StarAllKeysEvent C tagV2D80 s yHub yGate G Tg)).card
      ≤ tagV2AllKeysNum := by
  have hfr := C.fiber_r PQSB.secpQ_ne_two (by rw [hc, hr]; exact PQSB.secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, PQSB.neg_r_val C hr]; exact PQSB.secpR_ge.2
  have hqle : PQSB.secpQ ≤ 2 ^ 256 := PQSB.secpQ_range.2.le
  have hcq : PQSB.secpP - PQSB.secpQ ≤ PQSB.secpQ := by decide +kernel
  have he28 : ∀ d : ℕ, d - 7 - derLen C.r.val = d - 28 := fun d => by
    rw [hr, PQSB.derLen_secpR]; omega
  have he40 : ∀ d : ℕ, d - 7 - derLen (-C.r).val = d - 40 := fun d => by
    rw [PQSB.neg_r_val C hr, PQSB.derLen_secpQ_sub_secpR]; omega
  have hKD : ∀ d : ℕ, PQSB.KD PQSB.secpQ d = PQSB.KDc PQSB.secpQ d := fun d =>
    PQSB.KD_eq_KDc hqle d
  have hJD : ∀ d : ℕ, PQSB.JD PQSB.secpQ C.c d = PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) d :=
    fun d => by rw [hc, PQSB.JD_eq_JDc hqle hcq d]
  have hD59 : ∀ i : Fin 8, tagV2D80 i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i : Fin 8, 2 * PQSB.Lmax (tagV2D80 i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [he28]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star_allkeys_gen C PQSB.secpQ_ne_two hfr hneg tagV2D80 hL tagV2AllKeysPerm
    s hs_dist yHub yGate hdiff G Tg
  have hU_eq : ∀ i, starAllKeysUGen C tagV2D80 i = tagV2AllKeysU i := fun i => by
    simp only [starAllKeysUGen, tagV2AllKeysU, he28, he40, hc]
  have hE_eq : ∀ i, starAllKeysEGen C tagV2D80 i = tagV2AllKeysE i := fun i => by
    simp only [starAllKeysEGen, tagV2AllKeysE, genOtherSecp, hKD, hJD]
  have hT_eq : starAllKeysTGen C tagV2D80 = tagV2AllKeysT := by
    simp only [starAllKeysTGen, tagV2AllKeysT, genOtherSecp, he28, he40, hKD, hJD]
  simp only [hU_eq, hE_eq, hT_eq] at h1
  calc _ ≤ PQSB.tagV2ArrangementCount 114 G Tg * tagV2AllKeysNum := h1
    _ ≤ 1 * tagV2AllKeysNum := Nat.mul_le_mul_right _ hA
    _ = tagV2AllKeysNum := one_mul _

end AllKeysSecp80

/-! ### Section 5: RO-Averaged `v ≠ 1` Tightening (Zero Script Byte Changes)

In the random-oracle model, non-`SIGHASH_ALL` gate digests `yGate : Fin H → Fin 256 → ZMod q`
are uniformly random alongside `z : Fin (H + 1) → ZMod q` (for any fixed `yHub`).
Conditioning on `v ≠ 1` eliminates the `256×` sighash-type multiplier on exceptional sets:
1. For matched (`B_i`) and cross-`B_j` (`j ≠ i`) gates at `v ≠ 1`, the two eliminated ECDSA
   equations jointly pin BOTH `z_i` AND `yGate i v`, leaving `q^255` free coordinates and
   moving `v ≠ 1` from the pair set `E` into the uniform-per-`z_hub` set `U_RO`.
2. Hub/gate non-`0x01` collisions (`∃ v ≠ 1, yGate i v = yHub v`) occupy at most `255 · q · q^255`
   out of `q^257` per gate (`badHubGateEq`), removing the external `hdiff` assumption completely.
3. Splitting the 3-variable cross-`A_j` (`j ≠ i`) event on gate `g0 = π 0` pushes the triple
   term below `2^(-104)` (8-spoke) and `2^(-105)`/`2^(-113)` (9-spoke). -/

section StarCrossKeyRO

variable {q : ℕ} [Fact q.Prime]

/-- Functions `y : Fin 256 → ZMod q` pinned to `val` at coordinate `v`. -/
noncomputable def pinCoord (v : Fin 256) (val : ZMod q) : Finset (Fin 256 → ZMod q) :=
  Fintype.piFinset fun w : Fin 256 => if w = v then {val} else univ

theorem mem_pinCoord {v : Fin 256} {val : ZMod q} {y : Fin 256 → ZMod q} :
    y ∈ pinCoord v val ↔ y v = val := by
  simp only [pinCoord, Fintype.mem_piFinset]
  constructor
  · intro h; simpa using h v
  · intro h w; split_ifs with hw
    · subst hw; exact mem_singleton.mpr h
    · exact mem_univ _

theorem card_pinCoord (v : Fin 256) (val : ZMod q) :
    (pinCoord v val).card = q ^ 255 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  unfold pinCoord
  rw [Fintype.card_piFinset]
  have hcard : ∀ w : Fin 256,
      (if w = v then ({val} : Finset (ZMod q)) else univ).card = if w ≠ v then q else 1 := by
    intro w
    by_cases hw : w = v
    · simp [hw]
    · simp [hw, ZMod.card]
  simp_rw [hcard, ← Finset.prod_filter, Finset.prod_const]
  congr 1
  have : (univ.filter fun w : Fin 256 => w ≠ v) = univ.erase v := by
    ext w; simp [mem_erase]
  rw [this, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

/-- Per-gate set of `(z_i, yGate_i)` where some non-`0x01` gate digest collides with `yHub`. -/
noncomputable def badHubGateEq (yHub : Fin 256 → ZMod q) :
    Finset (ZMod q × (Fin 256 → ZMod q)) :=
  ((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
    (univ : Finset (ZMod q)) ×ˢ pinCoord v (yHub v)

theorem card_badHubGateEq_le (yHub : Fin 256 → ZMod q) :
    (badHubGateEq yHub).card ≤ 255 * q * q ^ 255 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  unfold badHubGateEq
  calc _ ≤ ∑ v ∈ (univ : Finset (Fin 256)).erase 1,
          ((univ : Finset (ZMod q)) ×ˢ pinCoord v (yHub v)).card := card_biUnion_le
    _ = ∑ _v ∈ (univ : Finset (Fin 256)).erase 1, (q * q ^ 255) := by
        refine sum_congr rfl fun v _ => ?_
        rw [card_product, card_univ, ZMod.card, card_pinCoord]
    _ = 255 * q * q ^ 255 := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
        ring

theorem hdiff_of_not_mem_badHubGateEq {yHub yG : Fin 256 → ZMod q} {zi : ZMod q}
    (h : (zi, yG) ∉ badHubGateEq yHub) :
    ∀ v : Fin 256, v ≠ 1 → yHub v ≠ yG v := by
  intro v hv heq
  apply h
  unfold badHubGateEq
  rw [mem_biUnion]
  exact ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩,
    mem_product.mpr ⟨mem_univ _, mem_pinCoord.mpr heq.symm⟩⟩

section CurveRO

variable {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
variable (C : CurveData q E)

/-- Non-uniform pair set for `CrossKeyBAccepts` restricted to `v = 1, x ∉ {±r}` (`256×` smaller
than `crossBE`). -/
noncomputable def crossBE_v1 (D : ℕ) (si sj : ZMod q) : Finset (ZMod q × ZMod q) :=
  (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image fun idx4 =>
    ((C.r * cval C si p.1 p.2 idx4.1 idx4.2.2.1 + (p.1 : ZMod q) * cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2)
        / (C.r ^ 2 - (p.1 : ZMod q) ^ 2),
     ((p.1 : ZMod q) * cval C si p.1 p.2 idx4.1 idx4.2.2.1 + C.r * cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2)
        / (C.r ^ 2 - (p.1 : ZMod q) ^ 2))

theorem card_crossBE_v1_le (D : ℕ) (si sj : ZMod q) :
    (crossBE_v1 C D si sj).card ≤ 16 * KD q D + 48 * JD q C.c D :=
  card_image_idx_le C _ D

/-- RO-averaged `v ≠ 1` gate set for fixed `z_hub`: for both matched (`si = sj`) and cross-`B_j`
(`si ≠ ±sj`) predicates, each `(v ≠ 1, x, t, e, f, U, V)` pins BOTH `z_i` and `yGate v`,
leaving `q^255` free coordinates. -/
noncomputable def pairVne1RO (D : ℕ) (si sj : ZMod q) (yHub : Fin 256 → ZMod q)
    (z8 : ZMod q) : Finset (ZMod q × (Fin 256 → ZMod q)) :=
  ((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
    (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).biUnion fun idx4 =>
      ({(C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)} : Finset (ZMod q)) ×ˢ
        pinCoord v (((p.1 : ZMod q) * z8 + cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / C.r)

theorem card_pairVne1RO_le (D : ℕ) (si sj : ZMod q) (yHub : Fin 256 → ZMod q) (z8 : ZMod q) :
    (pairVne1RO C D si sj yHub z8).card ≤
      255 * (16 * KD q D + 48 * JD q C.c D) * q ^ 255 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  unfold pairVne1RO
  have hinner : ∀ v : Fin 256,
      ((pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).biUnion fun idx4 =>
        ({(C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)} : Finset (ZMod q)) ×ˢ
          pinCoord v (((p.1 : ZMod q) * z8 + cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / C.r)).card
      ≤ (16 * KD q D + 48 * JD q C.c D) * q ^ 255 := by
    intro v
    calc _ ≤ ∑ p ∈ pairsD q D, ((idx C (p.1 : ZMod q)).biUnion fun idx4 =>
              ({(C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)} : Finset (ZMod q)) ×ˢ
                pinCoord v (((p.1 : ZMod q) * z8 + cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / C.r)).card :=
          card_biUnion_le
      _ ≤ ∑ p ∈ pairsD q D, ((if p.1 < C.c then 64 else 16) * q ^ 255) := by
          refine sum_le_sum fun p hp => ?_
          have hlt : p.1 < q := (mem_pairsD.mp hp).1.2
          have hidx := card_idx_le C (p.1 : ZMod q)
          rw [ZMod.val_cast_of_lt hlt] at hidx
          calc _ ≤ ∑ idx4 ∈ idx C (p.1 : ZMod q),
                (({(C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)} : Finset (ZMod q)) ×ˢ
                  pinCoord v (((p.1 : ZMod q) * z8 + cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / C.r)).card :=
              card_biUnion_le
            _ = ∑ _idx4 ∈ idx C (p.1 : ZMod q), q ^ 255 := by
                refine sum_congr rfl fun idx4 _ => ?_
                rw [card_product, card_singleton, one_mul, card_pinCoord]
            _ = (idx C (p.1 : ZMod q)).card * q ^ 255 := by rw [sum_const, smul_eq_mul]
            _ ≤ (if p.1 < C.c then 64 else 16) * q ^ 255 := Nat.mul_le_mul_right _ hidx
      _ = (∑ p ∈ pairsD q D, if p.1 < C.c then 64 else 16) * q ^ 255 := by
          rw [← Finset.sum_mul]
      _ = (16 * KD q D + 48 * JD q C.c D) * q ^ 255 := by rw [sum_weights_pairsD]
  calc _ ≤ ∑ v ∈ (univ : Finset (Fin 256)).erase 1,
          ((pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).biUnion fun idx4 =>
            ({(C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)} : Finset (ZMod q)) ×ˢ
              pinCoord v (((p.1 : ZMod q) * z8 + cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / C.r)).card :=
        card_biUnion_le
    _ ≤ ∑ _v ∈ (univ : Finset (Fin 256)).erase 1, ((16 * KD q D + 48 * JD q C.c D) * q ^ 255) :=
        sum_le_sum fun v _ => hinner v
    _ = 255 * (16 * KD q D + 48 * JD q C.c D) * q ^ 255 := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
        ring

open scoped Classical in
/-- Fiber-lifted `crossAiU` over `(z_i, yGate_i)` for fixed `(yHub, z_hub)`. -/
noncomputable def crossAiURO (D : ℕ) (si : ZMod q) (yHub : Fin 256 → ZMod q)
    (z8 : ZMod q) : Finset (ZMod q × (Fin 256 → ZMod q)) :=
  (univ : Finset (Fin 256 → ZMod q)).biUnion fun yG =>
    (crossAiU C D si yHub yG z8).image fun zi => (zi, yG)

open scoped Classical in
theorem mem_crossAiURO_of_mem {D : ℕ} {si : ZMod q} {yHub yG : Fin 256 → ZMod q} {z8 zi : ZMod q}
    (h : zi ∈ crossAiU C D si yHub yG z8) :
    (zi, yG) ∈ crossAiURO C D si yHub z8 :=
  mem_biUnion.mpr ⟨yG, mem_univ _, mem_image.mpr ⟨zi, h, rfl⟩⟩

open scoped Classical in
theorem card_crossAiURO_le (hneg : C.c ≤ (-C.r).val) (D : ℕ) (si : ZMod q)
    (yHub : Fin 256 → ZMod q) (z8 : ZMod q) :
    (crossAiURO C D si yHub z8).card ≤
      (3 + 4 * Lmax (D - 7 - derLen (-C.r).val) +
        255 * 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2))) * q * q ^ 255 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  unfold crossAiURO
  calc _ ≤ ∑ yG : Fin 256 → ZMod q, ((crossAiU C D si yHub yG z8).image fun zi => (zi, yG)).card :=
        card_biUnion_le
    _ ≤ ∑ _yG : Fin 256 → ZMod q,
          (3 + 4 * Lmax (D - 7 - derLen (-C.r).val) +
            255 * 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2))) :=
        sum_le_sum fun yG _ => card_image_le.trans (card_crossAiU_le C hneg D si yHub yG z8)
    _ = q ^ 256 * (3 + 4 * Lmax (D - 7 - derLen (-C.r).val) +
          255 * 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2))) := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul]
    _ = (3 + 4 * Lmax (D - 7 - derLen (-C.r).val) +
          255 * 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2))) * q * q ^ 255 := by
        have hpow : q ^ 256 = q * q ^ 255 := by ring
        rw [hpow]; ring

/-- **RO-averaged matched-gate classification:** separates `v ≠ 1` into `pairVne1RO` (uniform
per `z_hub`, losing a factor `1/q` on `yGate v`) leaving only `v = 1, x ∉ {±r}` (`excGen`) in
the non-uniform pair set. -/
theorem relaxed_imp_ro (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {D : ℕ} (hL : 2 * Lmax (D - 7 - derLen C.r.val) < q)
    {s : ZMod q} {yHub yGate : Fin 256 → ZMod q} {z8 zi : ZMod q}
    (h : RelaxedAccepts C D s yHub yGate z8 zi) :
    zi ∈ starMatchedU (Lmax (D - 7 - derLen C.r.val)) s z8 ∨
    zi ∈ ((sumsNeg C D s).image fun sm => sm - z8) ∨
    (zi, yGate) ∈ pairVne1RO C D s s yHub z8 ∨
    (z8, zi) ∈ excGen C D s := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨A, B, x, t, v, hx0, hxq, ht0, htq, hlen, h1, h2, h3, h4⟩ := h
  have hr_ne : C.r ≠ 0 := h2.2.1
  obtain ⟨e, he, h1'⟩ := opening_eq C hfr h1
  obtain ⟨f, hf, h2'⟩ := opening_eq C hfr h2
  obtain ⟨U, hU, hxU, h4'⟩ := h4.exists_point
  obtain ⟨V, hV, hxV, h3'⟩ := h3.exists_point
  have hUfib : U ∈ C.fib (x : ZMod q) := hxU ▸ C.mem_fib U hU
  have hVfib : V ∈ C.fib (x : ZMod q) := hxV ▸ C.mem_fib V hV
  have hp : (x, t) ∈ pairsD q D := mem_pairsD.mpr ⟨⟨hx0, hxq⟩, ⟨ht0, htq⟩, hlen⟩
  have hsign : ∀ g : ZMod q, (g = 1 ∨ g = -1) → g ∈ signs q := fun g hg => by
    simp only [signs, mem_insert, mem_singleton]; exact hg
  have hi : (e, f, U, V) ∈ idx C (x : ZMod q) := by
    simp only [idx, mem_product]
    exact ⟨hsign e he, hsign f hf, hUfib, hVfib⟩
  have hx0' : (x : ZMod q) ≠ 0 := by
    intro h0; have := ZMod.val_cast_of_lt hxq; rw [h0, ZMod.val_zero] at this; omega
  by_cases hv : v = 1
  · subst hv
    rw [dig, ite_eq_left rfl] at h3' h4'
    by_cases hxr : (x : ZMod q) = C.r
    · left
      have hxval : x = C.r.val := by rw [← hxr, ZMod.val_cast_of_lt hxq]
      have htL : t ≤ Lmax (D - 7 - derLen C.r.val) := by
        rw [← hxval]; exact le_Lmax_of_len ht0 hlen
      rw [hxr] at h4' hxU
      obtain ⟨a, ha, hUa⟩ : ∃ a : ZMod q, (a = 1 ∨ a = -1) ∧ U = a • C.R := by
        rcases hfr U hU hxU with rfl | rfl
        · exact ⟨1, Or.inl rfl, (one_smul _ _).symm⟩
        · exact ⟨-1, Or.inr rfl, (neg_one_smul _ _).symm⟩
      have h4'' : z8 • C.G + C.r • A = (a * (t : ZMod q)) • C.R := by
        rw [h4', hUa, smul_smul, mul_comm]
      exact mem_starMatchedU_of_distPred hq hL
        (distPred_of_relation hL he ha ht0 htL (fixed_r_relation C hq h1' h4''))
    · by_cases hxnr : (x : ZMod q) = -C.r
      · right; left
        have hxval : x = (-C.r).val := by rw [← hxnr, ZMod.val_cast_of_lt hxq]
        have htL : t ≤ Lmax (D - 7 - derLen (-C.r).val) := by
          rw [← hxval]; exact le_Lmax_of_len ht0 hlen
        rw [hxnr] at h4' hUfib
        have hsum : (z8 + zi) • C.G = (t : ZMod q) • U + (e * s) • C.R := by
          linear_combination (norm := module) h4' + h1'
        have hsum' : z8 + zi = C.coord ((t : ZMod q) • U + (e * s) • C.R) := by
          rw [← hsum, C.coord_smul]
        have hmem : z8 + zi ∈ sumsNeg C D s := by
          unfold sumsNeg; rw [mem_image]
          exact ⟨(t, U, e), by simp only [mem_product, mem_Icc]; exact ⟨⟨ht0, htL⟩, hUfib, hsign e he⟩,
            hsum'.symm⟩
        exact mem_image.mpr ⟨z8 + zi, hmem, by ring⟩
      · right; right; right
        have c1 := cval_eq C h1' h4'
        have c2 := cval_eq C h2' h3'
        have hdet : C.r ^ 2 - (x : ZMod q) ^ 2 ≠ 0 := by
          have hfac : C.r ^ 2 - (x : ZMod q) ^ 2 = (C.r - x) * (C.r + x) := by ring
          rw [hfac]
          refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm hxr)) ?_
          intro h0; exact hxnr (by linear_combination h0)
        unfold excGen
        rw [mem_biUnion]
        refine ⟨(x, t), hp, mem_image.mpr ⟨(e, f, U, V), hi, ?_⟩⟩
        unfold sol1
        simp only [Prod.mk.injEq]
        rw [← c1, ← c2]
        constructor
        · rw [div_eq_iff hdet]; ring
        · rw [div_eq_iff hdet]; ring
  · right; right; left
    rw [dig, ite_eq_right hv] at h3' h4'
    have c1 := cval_eq C h1' h4'
    have c2 := cval_eq C h2' h3'
    unfold pairVne1RO
    rw [mem_biUnion]
    refine ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, mem_biUnion.mpr ⟨(x, t), hp,
      mem_biUnion.mpr ⟨(e, f, U, V), hi, mem_product.mpr ⟨mem_singleton.mpr ?_,
        mem_pinCoord.mpr ?_⟩⟩⟩⟩
    · symm; rw [← c1, div_eq_iff hx0']; ring
    · symm; rw [← c2, div_eq_iff hr_ne]; ring

/-- **RO-averaged Cross-Key Lemma 1 (`B_j`, `j ≠ i`):** separates `v ≠ 1` into `pairVne1RO`
leaving only `v = 1, x ∉ {±r}` (`crossBE_v1`) in the non-uniform pair set. -/
theorem crossB_imp_ro (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {D : ℕ} {si sj : ZMod q} (hne1 : si ≠ sj) (hne2 : si ≠ -sj)
    {yHub yGate : Fin 256 → ZMod q} {z8 zi : ZMod q}
    (h : CrossKeyBAccepts C D si sj yHub yGate z8 zi) :
    zi ∈ crossBU C D si sj z8 ∨
    (zi, yGate) ∈ pairVne1RO C D si sj yHub z8 ∨
    (z8, zi) ∈ crossBE_v1 C D si sj := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨Ai, Bj, x, t, v, hx0, hxq, ht0, htq, hlen, hA1, hB0, hBT, hAT⟩ := h
  have hr_ne : C.r ≠ 0 := hB0.2.1
  obtain ⟨e, he, h1⟩ := opening_eq C hfr hA1
  obtain ⟨f, hf, h2⟩ := opening_eq C hfr hB0
  obtain ⟨U, hU, hxU, h4⟩ := hAT.exists_point
  obtain ⟨V, hV, hxV, h3⟩ := hBT.exists_point
  have hUfib : U ∈ C.fib (x : ZMod q) := hxU ▸ C.mem_fib U hU
  have hVfib : V ∈ C.fib (x : ZMod q) := hxV ▸ C.mem_fib V hV
  have hp : (x, t) ∈ pairsD q D := mem_pairsD.mpr ⟨⟨hx0, hxq⟩, ⟨ht0, htq⟩, hlen⟩
  have hsign : ∀ g : ZMod q, (g = 1 ∨ g = -1) → g ∈ signs q := fun g hg => by
    simp only [signs, mem_insert, mem_singleton]; exact hg
  have hi : (e, f, U, V) ∈ idx C (x : ZMod q) := by
    simp only [idx, mem_product]
    exact ⟨hsign e he, hsign f hf, hUfib, hVfib⟩
  have hx0' : (x : ZMod q) ≠ 0 := by
    intro h0; have := ZMod.val_cast_of_lt hxq; rw [h0, ZMod.val_zero] at this; omega
  by_cases hv : v = 1
  · subst hv
    rw [dig, ite_eq_left rfl] at h3 h4
    by_cases hxr : (x : ZMod q) = C.r
    · left
      rw [hxr] at h3 h4 hxU hxV
      obtain ⟨a, ha, hUa⟩ : ∃ a : ZMod q, (a = 1 ∨ a = -1) ∧ U = a • C.R := by
        rcases hfr U hU hxU with rfl | rfl
        · exact ⟨1, Or.inl rfl, (one_smul _ _).symm⟩
        · exact ⟨-1, Or.inr rfl, (neg_one_smul _ _).symm⟩
      obtain ⟨b, hb, hVb⟩ : ∃ b : ZMod q, (b = 1 ∨ b = -1) ∧ V = b • C.R := by
        rcases hfr V hV hxV with rfl | rfl
        · exact ⟨1, Or.inl rfl, (one_smul _ _).symm⟩
        · exact ⟨-1, Or.inr rfl, (neg_one_smul _ _).symm⟩
      have h4' : z8 • C.G + C.r • Ai = (a * (t : ZMod q)) • C.R := by
        rw [h4, hUa, smul_smul, mul_comm]
      have h3' : zi • C.G + C.r • Bj = (b * (t : ZMod q)) • C.R := by
        rw [h3, hVb, smul_smul, mul_comm]
      have eqA : 2 * (z8 - zi) + e * si = a * (t : ZMod q) := fixed_r_relation C hq h1 h4'
      have eqB : 2 * (z8 - zi) + b * (t : ZMod q) = f * sj := by
        have h' := fixed_r_relation C hq h3' h2
        linear_combination h'
      have h2ne := two_ne_zero_zmod hq
      have h4ne : (4 : ZMod q) ≠ 0 := by
        have : (4 : ZMod q) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2ne h2ne
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · have h4z : 4 * (z8 - zi) = f * sj - e * si := by linear_combination eqA + eqB
        have hzi : zi = z8 - (4⁻¹ : ZMod q) * (f * sj - e * si) := by
          rw [← h4z]
          have : (4⁻¹ : ZMod q) * (4 * (z8 - zi)) = z8 - zi := by
            rw [← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]
          rw [this]; ring
        rw [crossBU, mem_union]
        exact Or.inl (mem_image.mpr ⟨(e, f), mem_product.mpr ⟨hsign e he, hsign f hf⟩, hzi.symm⟩)
      · exfalso
        have h0 : e * si + f * sj = 0 := by linear_combination eqA - eqB
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact hne2 (by linear_combination h0)
        · exact hne1 (by linear_combination h0)
        · exact hne1 (by linear_combination -h0)
        · exact hne2 (by linear_combination -h0)
      · exfalso
        have h0 : e * si + f * sj = 0 := by linear_combination eqA - eqB
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact hne2 (by linear_combination h0)
        · exact hne1 (by linear_combination h0)
        · exact hne1 (by linear_combination -h0)
        · exact hne2 (by linear_combination -h0)
      · have h4z : 4 * (z8 - zi) = f * sj - e * si := by linear_combination eqA + eqB
        have hzi : zi = z8 - (4⁻¹ : ZMod q) * (f * sj - e * si) := by
          rw [← h4z]
          have : (4⁻¹ : ZMod q) * (4 * (z8 - zi)) = z8 - zi := by
            rw [← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]
          rw [this]; ring
        rw [crossBU, mem_union]
        exact Or.inl (mem_image.mpr ⟨(e, f), mem_product.mpr ⟨hsign e he, hsign f hf⟩, hzi.symm⟩)
    · by_cases hxnr : (x : ZMod q) = -C.r
      · left
        have hxval : x = (-C.r).val := by rw [← hxnr, ZMod.val_cast_of_lt hxq]
        have htL : t ≤ Lmax (D - 7 - derLen (-C.r).val) := by
          rw [← hxval]; exact le_Lmax_of_len ht0 hlen
        rw [hxnr] at h4 hUfib
        have hsum : (z8 + zi) • C.G = (t : ZMod q) • U + (e * si) • C.R := by
          linear_combination (norm := module) h4 + h1
        have hsum' : z8 + zi = C.coord ((t : ZMod q) • U + (e * si) • C.R) := by
          rw [← hsum, C.coord_smul]
        have hmem : z8 + zi ∈ sumsNeg C D si := by
          unfold sumsNeg; rw [mem_image]
          exact ⟨(t, U, e), by simp only [mem_product, mem_Icc]; exact ⟨⟨ht0, htL⟩, hUfib, hsign e he⟩,
            hsum'.symm⟩
        rw [crossBU, mem_union]
        exact Or.inr (mem_image.mpr ⟨z8 + zi, hmem, by ring⟩)
      · right; right
        have c1 := cval_eq C h1 h4
        have c2 := cval_eq C h2 h3
        have hdet : C.r ^ 2 - (x : ZMod q) ^ 2 ≠ 0 := by
          have hfac : C.r ^ 2 - (x : ZMod q) ^ 2 = (C.r - x) * (C.r + x) := by ring
          rw [hfac]
          refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm hxr)) ?_
          intro h0; exact hxnr (by linear_combination h0)
        unfold crossBE_v1
        rw [mem_biUnion]
        refine ⟨(x, t), hp, mem_image.mpr ⟨(e, f, U, V), hi, ?_⟩⟩
        simp only [Prod.mk.injEq]
        rw [← c1, ← c2]
        constructor
        · rw [div_eq_iff hdet]; ring
        · rw [div_eq_iff hdet]; ring
  · right; left
    rw [dig, ite_eq_right hv] at h3 h4
    have c1 := cval_eq C h1 h4
    have c2 := cval_eq C h2 h3
    unfold pairVne1RO
    rw [mem_biUnion]
    refine ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, mem_biUnion.mpr ⟨(x, t), hp,
      mem_biUnion.mpr ⟨(e, f, U, V), hi, mem_product.mpr ⟨mem_singleton.mpr ?_,
        mem_pinCoord.mpr ?_⟩⟩⟩⟩
    · symm; rw [← c1, div_eq_iff hx0']; ring
    · symm; rw [← c2, div_eq_iff hr_ne]; ring

end CurveRO

/-! ### Section 5a: 8-Spoke RO-Averaged Peeling & Gate-`g0` Triple Lift -/

private def unsplitStarRO (z8 : ZMod q) (spokes : Fin 8 → ZMod q × (Fin 256 → ZMod q)) :
    (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) :=
  (unsplitStar z8 (fun i => (spokes i).1), fun i => (spokes i).2)

omit [Fact q.Prime] in
private theorem unsplitStarRO_eq (p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q)) :
    unsplitStarRO (p.1 (Fin.last 8)) (fun i : Fin 8 => (p.1 i.castSucc, p.2 i)) = p :=
  Prod.ext (unsplitStar_eq p.1) rfl

open scoped Classical in
theorem card_star_main_ro
    (U : Fin 8 → ZMod q → Finset (ZMod q × (Fin 256 → ZMod q))) (u : Fin 8 → ℕ)
    (hU : ∀ i z8, (U i z8).card ≤ u i * q ^ 255) :
    (univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
      ∀ i : Fin 8, (p.1 i.castSucc, p.2 i) ∈ U i (p.1 (Fin.last 8))).card
      ≤ (q * ∏ i : Fin 8, u i) * (q ^ 255) ^ 8 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
    ∀ i : Fin 8, (p.1 i.castSucc, p.2 i) ∈ U i (p.1 (Fin.last 8))
  have hsub : S ⊆ (univ : Finset (ZMod q)).biUnion fun z8 =>
      (Fintype.piFinset fun i : Fin 8 => U i z8).image (unsplitStarRO z8) := by
    intro p hp
    have hmem := (mem_filter.mp hp).2
    rw [mem_biUnion]
    refine ⟨p.1 (Fin.last 8), mem_univ _,
      mem_image.mpr ⟨fun i => (p.1 i.castSucc, p.2 i), Fintype.mem_piFinset.mpr hmem,
        unsplitStarRO_eq p⟩⟩
  calc S.card
      ≤ ∑ z8 : ZMod q, ((Fintype.piFinset fun i : Fin 8 => U i z8).image (unsplitStarRO z8)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _z8 : ZMod q, (∏ i : Fin 8, (u i * q ^ 255)) := by
        refine sum_le_sum fun z8 _ => card_image_le.trans ?_
        rw [Fintype.card_piFinset]
        exact Finset.prod_le_prod fun i _ => hU i z8
    _ = q * ((∏ i : Fin 8, u i) * (q ^ 255) ^ 8) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
          sum_const, card_univ, ZMod.card, smul_eq_mul]
    _ = (q * ∏ i : Fin 8, u i) * (q ^ 255) ^ 8 := by ring

open scoped Classical in
theorem card_star_exc_step_ro (π : Fin 8 ≃ Fin 8)
    (U : Fin 8 → ZMod q → Finset (ZMod q × (Fin 256 → ZMod q)))
    (E : Fin 8 → Finset (ZMod q × ZMod q))
    (u : Fin 8 → ℕ) (e : Fin 8 → ℕ)
    (hU : ∀ i z8, (U i z8).card ≤ u i * q ^ 255) (hE : ∀ i, (E i).card ≤ e i) (k : Fin 8) :
    (univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
      (∀ m : Fin 8, m < k → (p.1 (π m).castSucc, p.2 (π m)) ∈ U (π m) (p.1 (Fin.last 8))) ∧
      (p.1 (Fin.last 8), p.1 (π k).castSucc) ∈ E (π k)).card
      ≤ ((∏ m : Fin 8, if m < k then u (π m) else 1) * e (π k) * q ^ (15 - 2 * k.val)) *
          (q ^ 255) ^ 8 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
    (∀ m : Fin 8, m < k → (p.1 (π m).castSucc, p.2 (π m)) ∈ U (π m) (p.1 (Fin.last 8))) ∧
    (p.1 (Fin.last 8), p.1 (π k).castSucc) ∈ E (π k)
  let box : (ZMod q × ZMod q) → Fin 8 → Finset (ZMod q × (Fin 256 → ZMod q)) := fun pr m =>
    if m < k then U (π m) pr.1
    else if m = k then ({pr.2} : Finset (ZMod q)) ×ˢ univ
    else univ
  let recon : (ZMod q × ZMod q) → (Fin 8 → ZMod q × (Fin 256 → ZMod q)) →
      (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) :=
    fun pr v => unsplitStarRO pr.1 (fun i => v (π.symm i))
  have hsub : S ⊆ (E (π k)).biUnion fun pr => (Fintype.piFinset (box pr)).image (recon pr) := by
    intro p hp
    obtain ⟨hprev, hEk⟩ := (mem_filter.mp hp).2
    rw [mem_biUnion]
    refine ⟨(p.1 (Fin.last 8), p.1 (π k).castSucc), hEk,
      mem_image.mpr ⟨fun m => (p.1 (π m).castSucc, p.2 (π m)), ?_, ?_⟩⟩
    · rw [Fintype.mem_piFinset]
      intro m; dsimp only [box]
      split_ifs with hlt heq
      · exact hprev m hlt
      · subst heq; exact mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩
      · exact mem_univ _
    · dsimp only [recon]
      have hsp : (fun i : Fin 8 => (p.1 (π (π.symm i)).castSucc, p.2 (π (π.symm i)))) =
          fun i : Fin 8 => (p.1 i.castSucc, p.2 i) := by funext i; simp
      rw [hsp, unsplitStarRO_eq]
  have hbox_card : ∀ pr : ZMod q × ZMod q,
      (Fintype.piFinset (box pr)).card ≤
        ((∏ m : Fin 8, if m < k then u (π m) else 1) * q ^ (15 - 2 * k.val)) * (q ^ 255) ^ 8 := by
    intro pr
    rw [Fintype.card_piFinset]
    have hle : ∀ m : Fin 8, (box pr m).card ≤
        ((if m < k then u (π m) else 1) * (if m = k then q else if k < m then q ^ 2 else 1)) *
          q ^ 255 := by
      intro m; dsimp only [box]
      by_cases hlt : m < k
      · have hne : m ≠ k := ne_of_lt hlt
        have hnot : ¬ k < m := not_lt.mpr (le_of_lt hlt)
        simp only [hlt, hne, hnot, ↓reduceIte, mul_one]
        exact hU (π m) pr.1
      · by_cases heq : m = k
        · subst heq
          simp only [lt_irrefl, ↓reduceIte, one_mul, card_product, card_singleton, card_univ,
            Fintype.card_fun, ZMod.card, Fintype.card_fin]
          have : q ^ 256 = q * q ^ 255 := by ring
          omega
        · have hgt : k < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          simp only [hlt, heq, hgt, ↓reduceIte, one_mul, card_univ, Fintype.card_prod,
            Fintype.card_fun, ZMod.card, Fintype.card_fin]
          have : q * q ^ 256 = q ^ 2 * q ^ 255 := by ring
          omega
    have hqpow : (∏ m : Fin 8, if m = k then q else if k < m then q ^ 2 else 1) =
        q ^ (15 - 2 * k.val) := by
      have hsplit : ∀ m : Fin 8,
          (if m = k then q else if k < m then q ^ 2 else 1) =
          (if m = k then q else 1) * (if k < m then q ^ 2 else 1) := by
        intro m; by_cases h1 : m = k
        · subst h1; simp
        · by_cases h2 : k < m <;> simp [h1, h2]
      simp_rw [hsplit, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
      have h1 : (univ.filter fun m : Fin 8 => m = k).card = 1 := by
        rw [Finset.filter_eq', ite_eq_left (mem_univ k), card_singleton]
      have h2 : (univ.filter fun m : Fin 8 => k < m).card = 7 - k.val := by
        fin_cases k <;> decide
      rw [h1, h2, ← pow_mul, ← pow_add]
      congr 1; omega
    calc ∏ m : Fin 8, (box pr m).card
        ≤ ∏ m : Fin 8,
            (((if m < k then u (π m) else 1) * (if m = k then q else if k < m then q ^ 2 else 1)) *
              q ^ 255) := Finset.prod_le_prod fun m _ => hle m
      _ = ((∏ m : Fin 8, if m < k then u (π m) else 1) *
            (∏ m : Fin 8, if m = k then q else if k < m then q ^ 2 else 1)) * (q ^ 255) ^ 8 := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, card_univ,
            Fintype.card_fin]
      _ = ((∏ m : Fin 8, if m < k then u (π m) else 1) * q ^ (15 - 2 * k.val)) * (q ^ 255) ^ 8 := by
          rw [hqpow]
  calc S.card
      ≤ ∑ pr ∈ E (π k), ((Fintype.piFinset (box pr)).image (recon pr)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _pr ∈ E (π k),
          (((∏ m : Fin 8, if m < k then u (π m) else 1) * q ^ (15 - 2 * k.val)) * (q ^ 255) ^ 8) :=
        sum_le_sum fun pr _ => card_image_le.trans (hbox_card pr)
    _ = (E (π k)).card *
          (((∏ m : Fin 8, if m < k then u (π m) else 1) * q ^ (15 - 2 * k.val)) * (q ^ 255) ^ 8) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ e (π k) *
          (((∏ m : Fin 8, if m < k then u (π m) else 1) * q ^ (15 - 2 * k.val)) * (q ^ 255) ^ 8) :=
        Nat.mul_le_mul_right _ (hE (π k))
    _ = ((∏ m : Fin 8, if m < k then u (π m) else 1) * e (π k) * q ^ (15 - 2 * k.val)) *
          (q ^ 255) ^ 8 := by ring

open scoped Classical in
/-- Lifting a 3-variable triple set `T (yG i)` on coordinates `(8, i, j)` (`j ≠ i`) to
`(z, yG)` with no extra gate constraint (`i = g0 ∨ j = g0` case). -/
theorem card_star_triple_lift_plain_ro {i j : Fin 8} (hij : j ≠ i)
    (T : (Fin 256 → ZMod q) → Finset (ZMod q × ZMod q × ZMod q)) (B : ℕ)
    (hT : ∀ yGi, (T yGi).card ≤ B * q) :
    (univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
      (p.1 (Fin.last 8), p.1 i.castSucc, p.1 j.castSucc) ∈ T (p.2 i)).card
      ≤ (B * q ^ 15) * (q ^ 255) ^ 8 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
    (p.1 (Fin.last 8), p.1 i.castSucc, p.1 j.castSucc) ∈ T (p.2 i)
  have hsub : S ⊆ (univ : Finset (Fin 8 → Fin 256 → ZMod q)).biUnion fun yG =>
      (univ.filter fun z : Fin 9 → ZMod q =>
        (z (Fin.last 8), z i.castSucc, z j.castSucc) ∈ T (yG i)).image fun z => (z, yG) := by
    intro p hp
    rw [mem_biUnion]
    exact ⟨p.2, mem_univ _, mem_image.mpr ⟨p.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩⟩
  calc S.card
      ≤ ∑ yG : Fin 8 → Fin 256 → ZMod q,
          ((univ.filter fun z : Fin 9 → ZMod q =>
            (z (Fin.last 8), z i.castSucc, z j.castSucc) ∈ T (yG i)).image fun z => (z, yG)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _yG : Fin 8 → Fin 256 → ZMod q, (B * q * q ^ 6) :=
        sum_le_sum fun yG _ => card_image_le.trans
          ((card_star_triple_lift hij (T (yG i))).trans (Nat.mul_le_mul_right _ (hT (yG i))))
    _ = (q ^ 256) ^ 8 * (B * q * q ^ 6) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]
    _ = (B * q ^ 15) * (q ^ 255) ^ 8 := by
        have : (q ^ 256) ^ 8 = q ^ 8 * (q ^ 255) ^ 8 := by
          rw [show q ^ 256 = q * q ^ 255 by ring, mul_pow]
        rw [this]; ring

open scoped Classical in
/-- Lifting a 3-variable triple set `T (yG i)` on `(8, i, j)` together with the independent
gate-`g0` uniform constraint `(z g0, yG g0) ∈ U0 (z 8)` (`g0 ≠ i`, `g0 ≠ j`, `j ≠ i`). -/
theorem card_star_triple_lift_peel_ro {i j g0 : Fin 8} (hij : j ≠ i) (hgi : g0 ≠ i) (hgj : g0 ≠ j)
    (T : (Fin 256 → ZMod q) → Finset (ZMod q × ZMod q × ZMod q)) (B : ℕ)
    (hT : ∀ yGi, (T yGi).card ≤ B * q)
    (U0 : ZMod q → Finset (ZMod q × (Fin 256 → ZMod q))) (u0 : ℕ)
    (hU0 : ∀ z8, (U0 z8).card ≤ u0 * q ^ 255) :
    (univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
      (p.1 (Fin.last 8), p.1 i.castSucc, p.1 j.castSucc) ∈ T (p.2 i) ∧
      (p.1 g0.castSucc, p.2 g0) ∈ U0 (p.1 (Fin.last 8))).card
      ≤ (B * u0 * q ^ 13) * (q ^ 255) ^ 8 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
    (p.1 (Fin.last 8), p.1 i.castSucc, p.1 j.castSucc) ∈ T (p.2 i) ∧
    (p.1 g0.castSucc, p.2 g0) ∈ U0 (p.1 (Fin.last 8))
  let YOther := {m : Fin 8 // m ≠ g0} → Fin 256 → ZMod q
  let boxZ : (ZMod q × ZMod q × ZMod q) → ZMod q → Fin 8 → Finset (ZMod q) := fun t zg0 m =>
    if m = i then {t.2.1} else if m = j then {t.2.2} else if m = g0 then {zg0} else univ
  let recon : YOther → (ZMod q × ZMod q × ZMod q) → (ZMod q × (Fin 256 → ZMod q)) →
      (Fin 8 → ZMod q) → (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) :=
    fun yO t ug sp =>
      (unsplitStar t.1 sp, fun m => if hm : m = g0 then ug.2 else yO ⟨m, hm⟩)
  have hsub : S ⊆ (univ : Finset YOther).biUnion fun yO =>
      (T (yO ⟨i, hgi.symm⟩)).biUnion fun t =>
        (U0 t.1).biUnion fun ug =>
          (Fintype.piFinset (boxZ t ug.1)).image (recon yO t ug) := by
    intro p hp
    obtain ⟨hTm, hU0m⟩ := (mem_filter.mp hp).2
    let yO : YOther := fun m => p.2 m.1
    rw [mem_biUnion]
    refine ⟨yO, mem_univ _, mem_biUnion.mpr ⟨(p.1 (Fin.last 8), p.1 i.castSucc, p.1 j.castSucc),
      hTm, mem_biUnion.mpr ⟨(p.1 g0.castSucc, p.2 g0), hU0m,
        mem_image.mpr ⟨fun m => p.1 m.castSucc, ?_, ?_⟩⟩⟩⟩
    · rw [Fintype.mem_piFinset]
      intro m; dsimp only [boxZ]
      split_ifs with h1 h2 h3
      · subst h1; exact mem_singleton_self _
      · subst h2; exact mem_singleton_self _
      · subst h3; exact mem_singleton_self _
      · exact mem_univ _
    · dsimp only [recon]
      refine Prod.ext (unsplitStar_eq p.1) (funext fun m => ?_)
      dsimp only
      split_ifs with hm
      · subst hm; rfl
      · rfl
  have hbox : ∀ t ug, (Fintype.piFinset (boxZ t ug)).card = q ^ 5 := by
    intro t ug
    rw [Fintype.card_piFinset]
    have hcard_m : ∀ m : Fin 8, (boxZ t ug m).card =
        if m ≠ i ∧ m ≠ j ∧ m ≠ g0 then q else 1 := by
      intro m; dsimp only [boxZ]
      by_cases h1 : m = i
      · subst h1; simp
      · by_cases h2 : m = j
        · subst h2; simp [h1]
        · by_cases h3 : m = g0
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    simp_rw [hcard_m, ← Finset.prod_filter, Finset.prod_const]
    congr 1
    have hfc : (univ.filter fun m : Fin 8 => m ≠ i ∧ m ≠ j ∧ m ≠ g0).card = 5 := by
      fin_cases i <;> fin_cases j <;> fin_cases g0 <;>
        first | exact absurd rfl hij | exact absurd rfl hgi | exact absurd rfl hgj | decide
    exact hfc
  have hcardY : Fintype.card YOther = (q ^ 256) ^ 7 := by
    dsimp only [YOther]
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    congr 1
    have hsub8 : Fintype.card {m : Fin 8 // m ≠ g0} = 7 := by
      rw [Fintype.card_subtype]
      have hfilt : (univ.filter fun m : Fin 8 => m ≠ g0) = univ.erase g0 := by
        ext m; simp [mem_erase]
      rw [hfilt, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact hsub8
  calc S.card
      ≤ ∑ yO : YOther,
          ((T (yO ⟨i, hgi.symm⟩)).biUnion fun t =>
            (U0 t.1).biUnion fun ug =>
              (Fintype.piFinset (boxZ t ug.1)).image (recon yO t ug)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _yO : YOther, (B * q * (u0 * q ^ 255 * q ^ 5)) := by
        refine sum_le_sum fun yO _ => ?_
        calc _ ≤ ∑ t ∈ T (yO ⟨i, hgi.symm⟩),
                ((U0 t.1).biUnion fun ug =>
                  (Fintype.piFinset (boxZ t ug.1)).image (recon yO t ug)).card := card_biUnion_le
          _ ≤ ∑ _t ∈ T (yO ⟨i, hgi.symm⟩), (u0 * q ^ 255 * q ^ 5) := by
              refine sum_le_sum fun t _ => ?_
              calc _ ≤ ∑ ug ∈ U0 t.1,
                      ((Fintype.piFinset (boxZ t ug.1)).image (recon yO t ug)).card :=
                    card_biUnion_le
                _ ≤ ∑ _ug ∈ U0 t.1, q ^ 5 :=
                    sum_le_sum fun ug _ => card_image_le.trans (le_of_eq (hbox t ug.1))
                _ = (U0 t.1).card * q ^ 5 := by rw [sum_const, smul_eq_mul]
                _ ≤ (u0 * q ^ 255) * q ^ 5 := Nat.mul_le_mul_right _ (hU0 t.1)
          _ = (T (yO ⟨i, hgi.symm⟩)).card * (u0 * q ^ 255 * q ^ 5) := by
              rw [sum_const, smul_eq_mul]
          _ ≤ (B * q) * (u0 * q ^ 255 * q ^ 5) := Nat.mul_le_mul_right _ (hT _)
    _ = (q ^ 256) ^ 7 * (B * q * (u0 * q ^ 255 * q ^ 5)) := by
        rw [sum_const, card_univ, hcardY, smul_eq_mul]
    _ = (B * u0 * q ^ 13) * (q ^ 255) ^ 8 := by
        have : (q ^ 256) ^ 7 = q ^ 7 * (q ^ 255) ^ 7 := by
          rw [show q ^ 256 = q * q ^ 255 by ring, mul_pow]
        rw [this]; ring

/-! ### Section 5b: Polymorphic 8-Spoke RO-Averaged All-16-Key Bound -/

/-- RO-averaged all-16-key acceptance event on `(z, yGate)` for fixed `yHub` (NO `hdiff`
hypothesis needed). -/
def StarAllKeysROEvent {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 8 → ℕ) (s : Fin N → ZMod q)
    (yHub : Fin 256 → ZMod q) (G Tg : Finset (Fin N))
    (p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q)) : Prop :=
  StarAllKeysEvent C limits s yHub p.2 G Tg p.1

/-- Polymorphic RO-averaged per-gate uniform upper bound `u_ro(i)` (`|U_RO(i, z_8)| ≤ u_ro(i) · q^255`). -/
def starAllKeysUROGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  let diA := tagV2SlotDepth limits i (.a i)
  let uBase :=
    4 * PQSB.Lmax (limits i - 7 - derLen C.r.val) +
    4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) +
    (3 + 4 * PQSB.Lmax (diA - 7 - derLen (-C.r).val) +
      255 * 2 * (16 * C.c + 3 * PQSB.Lmax ((diA - 7) / 2))) +
    255 +
    ∑ j : Fin 8,
      if j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63 then
        8 + 4 * PQSB.Lmax (tagV2SlotDepth limits i (.b j) - 7 - derLen (-C.r).val)
      else 0
  let eVne1 :=
    (16 * PQSB.KD q (limits i) + 48 * PQSB.JD q C.c (limits i)) +
    ∑ j : Fin 8,
      if j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63 then
        16 * PQSB.KD q (tagV2SlotDepth limits i (.b j)) +
          48 * PQSB.JD q C.c (tagV2SlotDepth limits i (.b j))
      else 0
  uBase * q + 255 * eVne1

/-- Polymorphic RO-averaged per-gate `v = 1, x ∉ {±r}` non-uniform pair upper bound `e_ro(i)`. -/
def starAllKeysEROGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  let diA := tagV2SlotDepth limits i (.a i)
  (16 * PQSB.KD q (limits i) + 48 * PQSB.JD q C.c (limits i)) +
  (16 * PQSB.KD q diA + 48 * PQSB.JD q C.c diA) +
  ∑ j : Fin 8,
    if j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63 then
      16 * PQSB.KD q (tagV2SlotDepth limits i (.b j)) +
        48 * PQSB.JD q C.c (tagV2SlotDepth limits i (.b j))
    else 0

/-- Polymorphic RO-averaged 3-variable cross-key `A_j` (`j ≠ i`) numerator peeled on gate `g0 = π 0`. -/
def starAllKeysTROGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 8 → ℕ) (g0 : Fin 8) : ℕ :=
  ∑ i : Fin 8, ∑ j : Fin 8,
    if j ≠ i then
      let d := tagV2SlotDepth limits i (.a j)
      let base := 16 * PQSB.Lmax (d - 7 - derLen C.r.val) +
        16 * PQSB.Lmax (d - 7 - derLen (-C.r).val) +
        256 * (16 * PQSB.KD q d + 48 * PQSB.JD q C.c d)
      if i = g0 ∨ j = g0 then base * q ^ 15
      else base * starAllKeysUROGen C limits g0 * q ^ 13
    else 0

open scoped Classical in
/-- Polymorphic union bound over valid `Opt2212f` opening orders on `(z, yGate)`. -/
theorem card_star_ro_validF_biUnion {N q : ℕ} [Fact q.Prime]
    (G Tg : Finset (Fin N))
    (Ev : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) → Prop) [DecidablePred Ev]
    (P : (Fin 8 → Fin N) → (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) → Prop)
    [∀ f, DecidablePred (P f)]
    (hEv : ∀ p, Ev p → ∃ f : Fin 8 → Fin N, ∃ g : Fin 4 → Fin N,
      PQSB.IsTagV2Arrangement N G Tg f g ∧ P f p)
    (B : ℕ)
    (hB : ∀ f : Fin 8 → Fin N, (∃ g : Fin 4 → Fin N, PQSB.IsTagV2Arrangement N G Tg f g) →
      (univ.filter (P f)).card ≤ B) :
    (univ.filter Ev).card ≤ PQSB.tagV2ArrangementCount N G Tg * B := by
  let validF : Finset (Fin 8 → Fin N) :=
    univ.filter fun f : Fin 8 → Fin N => ∃ g : Fin 4 → Fin N, PQSB.IsTagV2Arrangement N G Tg f g
  have hsub : univ.filter Ev ⊆ validF.biUnion fun f => univ.filter (P f) := by
    intro p hp
    obtain ⟨f, g, hfg, hpf⟩ := hEv p (mem_filter.mp hp).2
    rw [mem_biUnion]
    exact ⟨f, mem_filter.mpr ⟨mem_univ _, g, hfg⟩, mem_filter.mpr ⟨mem_univ _, hpf⟩⟩
  have hcard : validF.card = PQSB.tagV2ArrangementCount N G Tg := by
    rw [← PQSB.tagV2OrderCount_eq G Tg]; rfl
  calc _ ≤ ∑ f ∈ validF, (univ.filter (P f)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _f ∈ validF, B := sum_le_sum fun f hf => hB f (mem_filter.mp hf).2
    _ = PQSB.tagV2ArrangementCount N G Tg * B := by rw [sum_const, smul_eq_mul, hcard]

open scoped Classical in
private noncomputable def starROU {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (C : CurveData q E) (limits : Fin 8 → ℕ) (s : Fin N → ZMod q)
    (yHub : Fin 256 → ZMod q) (f : Fin 8 → Fin N) (i : Fin 8) (z8 : ZMod q) :
    Finset (ZMod q × (Fin 256 → ZMod q)) :=
  ((starMatchedU (PQSB.Lmax (limits i - 7 - derLen C.r.val)) (s (f i)) z8 ×ˢ univ) ∪
   (((sumsNeg C (limits i) (s (f i))).image fun sm => sm - z8) ×ˢ univ) ∪
   crossAiURO C (tagV2SlotDepth limits i (.a i)) (s (f i)) yHub z8 ∪
   badHubGateEq yHub ∪
   ((univ.filter fun j : Fin 8 => j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63).biUnion
     fun j => crossBU C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z8 ×ˢ univ)) ∪
  (pairVne1RO C (limits i) (s (f i)) (s (f i)) yHub z8 ∪
   ((univ.filter fun j : Fin 8 => j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63).biUnion
     fun j => pairVne1RO C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub z8))

open scoped Classical in
private noncomputable def starROE2 {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (C : CurveData q E) (limits : Fin 8 → ℕ) (s : Fin N → ZMod q)
    (f : Fin 8 → Fin N) (i : Fin 8) : Finset (ZMod q × ZMod q) :=
  excGen C (limits i) (s (f i)) ∪
  crossAiE C (tagV2SlotDepth limits i (.a i)) (s (f i)) ∪
  ((univ.filter fun j : Fin 8 => j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63).biUnion
    fun j => crossBE_v1 C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)))

open scoped Classical in
private theorem card_starROU_le {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (C : CurveData q E) (hneg : C.c ≤ (-C.r).val) (limits : Fin 8 → ℕ)
    (s : Fin N → ZMod q) (yHub : Fin 256 → ZMod q) (f : Fin 8 → Fin N) (i : Fin 8) (z8 : ZMod q) :
    (starROU C limits s yHub f i z8).card ≤ starAllKeysUROGen C limits i * q ^ 255 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hpow256 : (univ : Finset (Fin 256 → ZMod q)).card = q * q ^ 255 := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; ring
  have h1 : (starMatchedU (PQSB.Lmax (limits i - 7 - derLen C.r.val)) (s (f i)) z8 ×ˢ
        (univ : Finset (Fin 256 → ZMod q))).card
      ≤ 4 * PQSB.Lmax (limits i - 7 - derLen C.r.val) * q * q ^ 255 := by
    rw [card_product, hpow256, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_starMatchedU_le _ _ _))
  have h2 : (((sumsNeg C (limits i) (s (f i))).image fun sm => sm - z8) ×ˢ
        (univ : Finset (Fin 256 → ZMod q))).card
      ≤ 4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) * q * q ^ 255 := by
    have hfib_nr : (C.fib (-C.r)).card ≤ 2 := by
      have := C.card_fib (-C.r); rwa [ite_eq_right (by omega)] at this
    have hsn : (((sumsNeg C (limits i) (s (f i))).image fun sm => sm - z8)).card
        ≤ 4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) := by
      refine card_image_le.trans (card_image_le.trans ?_)
      rw [card_product, card_product, Nat.card_Icc, Nat.add_sub_cancel]
      calc PQSB.Lmax (limits i - 7 - derLen (-C.r).val) * ((C.fib (-C.r)).card * (signs q).card)
          ≤ PQSB.Lmax (limits i - 7 - derLen (-C.r).val) * (2 * 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hfib_nr (card_signs_le _))
        _ = 4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) := by ring
    rw [card_product, hpow256, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsn)
  have h3 := card_crossAiURO_le C hneg (tagV2SlotDepth limits i (.a i)) (s (f i)) yHub z8
  have h4 := card_badHubGateEq_le yHub
  have h5 : ((univ.filter fun j : Fin 8 => j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63).biUnion
        fun j => crossBU C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z8 ×ˢ
          (univ : Finset (Fin 256 → ZMod q))).card
      ≤ (∑ j : Fin 8,
          if j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63 then
            8 + 4 * PQSB.Lmax (tagV2SlotDepth limits i (.b j) - 7 - derLen (-C.r).val)
          else 0) * q * q ^ 255 := by
    rw [← Finset.sum_filter, Finset.sum_mul, Finset.sum_mul]
    refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
    rw [card_product, hpow256, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (card_crossBU_le C hneg (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z8))
  have h6 := card_pairVne1RO_le C (limits i) (s (f i)) (s (f i)) yHub z8
  have h7 : ((univ.filter fun j : Fin 8 => j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63).biUnion
        fun j => pairVne1RO C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub z8).card
      ≤ 255 * (∑ j : Fin 8,
          if j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63 then
            16 * PQSB.KD q (tagV2SlotDepth limits i (.b j)) +
              48 * PQSB.JD q C.c (tagV2SlotDepth limits i (.b j))
          else 0) * q ^ 255 := by
    rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    exact card_biUnion_le.trans (sum_le_sum fun j _ =>
      card_pairVne1RO_le C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub z8)
  unfold starROU starAllKeysUROGen
  dsimp only
  have huA := (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)) h4)) h5)
  have huB := (card_union_le _ _).trans (Nat.add_le_add h6 h7)
  have huAll := (card_union_le _ _).trans (Nat.add_le_add huA huB)
  refine huAll.trans (le_of_eq ?_)
  ring

open scoped Classical in
private theorem card_starROE2_le {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (C : CurveData q E) (limits : Fin 8 → ℕ)
    (s : Fin N → ZMod q) (f : Fin 8 → Fin N) (i : Fin 8) :
    (starROE2 C limits s f i).card ≤ starAllKeysEROGen C limits i := by
  unfold starROE2 starAllKeysEROGen
  have h1 := card_excGen_le C (limits i) (s (f i))
  have h2 := card_crossAiE_le C (tagV2SlotDepth limits i (.a i)) (s (f i))
  have h3 : ((univ.filter fun j : Fin 8 => j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63).biUnion
        fun j => crossBE_v1 C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j))).card
      ≤ ∑ j : Fin 8,
          if j ≠ i ∧ tagV2SlotDepth limits i (.b j) ≤ 63 then
            16 * PQSB.KD q (tagV2SlotDepth limits i (.b j)) +
              48 * PQSB.JD q C.c (tagV2SlotDepth limits i (.b j))
          else 0 := by
    rw [← Finset.sum_filter]
    exact card_biUnion_le.trans (sum_le_sum fun j _ =>
      card_crossBE_v1_le C (tagV2SlotDepth limits i (.b j)) (s (f i)) (s (f j)))
  exact (card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)

open scoped Classical in
/-- **Polymorphic RO-averaged all-16-key star bound** over any prime `q`, pool size `N`, and
fixed `yHub` (averaging over `(z, yGate)`, ZERO `hdiff` hypothesis needed). -/
theorem star_allkeys_ro_gen {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) (limits : Fin 8 → ℕ)
    (hL : ∀ i : Fin 8, 2 * PQSB.Lmax (limits i - 7 - derLen C.r.val) < q)
    (π : Fin 8 ≃ Fin 8)
    (s : Fin N → ZMod q)
    (hs_dist : ∀ a b : Fin N, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod q)
    (G Tg : Finset (Fin N)) :
    (univ.filter (StarAllKeysROEvent C limits s yHub G Tg)).card
      ≤ PQSB.tagV2ArrangementCount N G Tg *
        ((q * (∏ i : Fin 8, starAllKeysUROGen C limits i) +
          (∑ k : Fin 8,
            (∏ m : Fin 8, if m < k then starAllKeysUROGen C limits (π m) else 1) *
            starAllKeysEROGen C limits (π k) * q ^ (15 - 2 * k.val)) +
          starAllKeysTROGen C limits (π 0)) * (q ^ 255) ^ 8) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let g0 : Fin 8 := π 0
  have hperF : ∀ f : Fin 8 → Fin N,
      (∃ g : Fin 4 → Fin N, PQSB.IsTagV2Arrangement N G Tg f g) →
      (univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
          StarAllKeysForF C limits s yHub p.2 f p.1).card ≤
        (q * (∏ i : Fin 8, starAllKeysUROGen C limits i) +
          (∑ k : Fin 8,
            (∏ m : Fin 8, if m < k then starAllKeysUROGen C limits (π m) else 1) *
            starAllKeysEROGen C limits (π k) * q ^ (15 - 2 * k.val)) +
          starAllKeysTROGen C limits g0) * (q ^ 255) ^ 8 := by
    intro f hf
    obtain ⟨g, hinj, -⟩ := hf
    have hgate_mem : ∀ (p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q)) (i : Fin 8)
        (slot : TagV2PkSlot),
        (∀ j : Fin 8, j ≠ i → slot ≠ .a j) →
        StarGateAllKeysAccepts C limits s yHub p.2 f i slot p.1 →
        (p.1 i.castSucc, p.2 i) ∈ starROU C limits s yHub f i (p.1 (Fin.last 8)) ∨
          (p.1 (Fin.last 8), p.1 i.castSucc) ∈ starROE2 C limits s f i := by
      intro p i slot hnoAj ⟨hdep, hpred⟩
      cases slot with
      | a j =>
        have hji : j = i := by by_contra hne; exact hnoAj j hne rfl
        subst j; dsimp only at hpred; rw [ite_eq_left rfl] at hpred
        by_cases hbad : (p.1 i.castSucc, p.2 i) ∈ badHubGateEq yHub
        · left; unfold starROU
          rw [mem_union, mem_union, mem_union]; exact Or.inl (Or.inl (Or.inr hbad))
        · rcases crossAi_imp C hq hfr (hdiff_of_not_mem_badHubGateEq hbad) hpred with hu | he'
          · left; unfold starROU
            rw [mem_union, mem_union, mem_union, mem_union]
            exact Or.inl (Or.inl (Or.inl (Or.inr (mem_crossAiURO_of_mem C hu))))
          · right; unfold starROE2
            rw [mem_union, mem_union]; exact Or.inl (Or.inr he')
      | b j =>
        dsimp only at hpred
        by_cases hji : j = i
        · subst j; rw [ite_eq_left rfl] at hpred
          rcases relaxed_imp_ro C hq hfr (hL i) hpred with hm | hneg_m | hvne | hgen
          · left; unfold starROU
            rw [mem_union, mem_union, mem_union, mem_union, mem_union]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_product.mpr ⟨hm, mem_univ _⟩)))))
          · left; unfold starROU
            rw [mem_union, mem_union, mem_union, mem_union, mem_union]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_product.mpr ⟨hneg_m, mem_univ _⟩)))))
          · left; unfold starROU
            rw [mem_union]; right; rw [mem_union]; exact Or.inl hvne
          · right; unfold starROE2
            rw [mem_union, mem_union]; exact Or.inl (Or.inl hgen)
        · rw [ite_eq_right hji] at hpred
          have hne_f : f i ≠ f j := fun heq => hji (hinj heq).symm
          obtain ⟨hne1, hne2⟩ := hs_dist (f i) (f j) hne_f
          rcases crossB_imp_ro C hq hfr hne1 hne2 hpred with hu | hvne | he'
          · left; unfold starROU
            rw [mem_union, mem_union]
            exact Or.inl (Or.inr (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hji, hdep⟩,
              mem_product.mpr ⟨hu, mem_univ _⟩⟩))
          · left; unfold starROU
            rw [mem_union]; right; rw [mem_union]
            exact Or.inr (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hji, hdep⟩, hvne⟩)
          · right; unfold starROE2
            rw [mem_union]
            exact Or.inr (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hji, hdep⟩, he'⟩)
    let SMain := univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
      ∀ i : Fin 8, (p.1 i.castSucc, p.2 i) ∈ starROU C limits s yHub f i (p.1 (Fin.last 8))
    let SExc : Fin 8 → Finset ((Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q)) := fun k =>
      univ.filter fun p =>
        (∀ m : Fin 8, m < k →
          (p.1 (π m).castSucc, p.2 (π m)) ∈ starROU C limits s yHub f (π m) (p.1 (Fin.last 8))) ∧
        (p.1 (Fin.last 8), p.1 (π k).castSucc) ∈ starROE2 C limits s f (π k)
    let SAj : Finset ((Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q)) :=
      (univ : Finset (Fin 8)).biUnion fun i =>
        (univ.filter fun j : Fin 8 => j ≠ i).biUnion fun j =>
          if i = g0 ∨ j = g0 then
            univ.filter fun p =>
              (p.1 (Fin.last 8), p.1 i.castSucc, p.1 j.castSucc) ∈
                crossAjT C (tagV2SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (p.2 i)
          else
            univ.filter fun p =>
              (p.1 (Fin.last 8), p.1 i.castSucc, p.1 j.castSucc) ∈
                crossAjT C (tagV2SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (p.2 i) ∧
              (p.1 g0.castSucc, p.2 g0) ∈ starROU C limits s yHub f g0 (p.1 (Fin.last 8))
    have hsplit : (univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
        StarAllKeysForF C limits s yHub p.2 f p.1) ⊆ SMain ∪ univ.biUnion SExc ∪ SAj := by
      intro p hp
      obtain ⟨pkSlot, hacc⟩ := (mem_filter.mp hp).2
      by_cases hAj : ∃ i j : Fin 8, j ≠ i ∧ pkSlot i = .a j
      · obtain ⟨i, j, hij, hslot⟩ := hAj
        by_cases h0 : i = g0 ∨ j = g0
        · rw [mem_union]; right
          have hi := hacc i; rw [hslot] at hi
          dsimp only [StarGateAllKeysAccepts] at hi; rw [ite_eq_right hij] at hi
          rw [mem_biUnion]
          refine ⟨i, mem_univ _, mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩, ?_⟩⟩
          rw [ite_eq_left h0]
          exact mem_filter.mpr ⟨mem_univ _, crossAj_imp C hq hfr hi.2⟩
        · by_cases hg0Aj : ∃ m : Fin 8, m ≠ g0 ∧ pkSlot g0 = .a m
          · obtain ⟨m, hmg0, hslot0⟩ := hg0Aj
            rw [mem_union]; right
            have hg0 := hacc g0; rw [hslot0] at hg0
            dsimp only [StarGateAllKeysAccepts] at hg0; rw [ite_eq_right hmg0] at hg0
            rw [mem_biUnion]
            refine ⟨g0, mem_univ _, mem_biUnion.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, hmg0⟩, ?_⟩⟩
            rw [ite_eq_left (Or.inl rfl)]
            exact mem_filter.mpr ⟨mem_univ _, crossAj_imp C hq hfr hg0.2⟩
          · push Not at hg0Aj
            rcases hgate_mem p g0 (pkSlot g0) hg0Aj (hacc g0) with hu0 | he0
            · rw [mem_union]; right
              have hi := hacc i; rw [hslot] at hi
              dsimp only [StarGateAllKeysAccepts] at hi; rw [ite_eq_right hij] at hi
              rw [mem_biUnion]
              refine ⟨i, mem_univ _, mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩, ?_⟩⟩
              rw [ite_eq_right h0]
              exact mem_filter.mpr ⟨mem_univ _, crossAj_imp C hq hfr hi.2, hu0⟩
            · rw [mem_union, mem_union]; left; right
              rw [mem_biUnion]
              exact ⟨0, mem_univ _, mem_filter.mpr ⟨mem_univ _, fun m hm => absurd hm (by omega), he0⟩⟩
      · push Not at hAj
        have hall : ∀ i : Fin 8,
            (p.1 i.castSucc, p.2 i) ∈ starROU C limits s yHub f i (p.1 (Fin.last 8)) ∨
            (p.1 (Fin.last 8), p.1 i.castSucc) ∈ starROE2 C limits s f i :=
          fun i => hgate_mem p i (pkSlot i) (fun j hj => hAj i j hj) (hacc i)
        rw [mem_union, mem_union]; left
        by_cases hm : ∀ k : Fin 8,
            (p.1 (π k).castSucc, p.2 (π k)) ∈ starROU C limits s yHub f (π k) (p.1 (Fin.last 8))
        · left
          refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
          have hmi := hm (π.symm i)
          rwa [Equiv.apply_symm_apply] at hmi
        · right
          push Not at hm
          set bad := univ.filter fun k : Fin 8 =>
            (p.1 (π k).castSucc, p.2 (π k)) ∉ starROU C limits s yHub f (π k) (p.1 (Fin.last 8))
          have hne : bad.Nonempty := by
            obtain ⟨k, hk⟩ := hm; exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
          let k0 := bad.min' hne
          have hk0_notU :
              (p.1 (π k0).castSucc, p.2 (π k0)) ∉ starROU C limits s yHub f (π k0) (p.1 (Fin.last 8)) :=
            (mem_filter.mp (min'_mem bad hne)).2
          have hk0_E : (p.1 (Fin.last 8), p.1 (π k0).castSucc) ∈ starROE2 C limits s f (π k0) :=
            (hall (π k0)).resolve_left hk0_notU
          have hprev : ∀ m : Fin 8, m < k0 →
              (p.1 (π m).castSucc, p.2 (π m)) ∈ starROU C limits s yHub f (π m) (p.1 (Fin.last 8)) := by
            intro m hm'; by_contra hnot
            exact not_le_of_gt hm' (min'_le bad m (mem_filter.mpr ⟨mem_univ _, hnot⟩))
          rw [mem_biUnion]
          exact ⟨k0, mem_univ _, mem_filter.mpr ⟨mem_univ _, hprev, hk0_E⟩⟩
    have hU_card : ∀ i z8,
        (starROU C limits s yHub f i z8).card ≤ starAllKeysUROGen C limits i * q ^ 255 :=
      fun i z8 => card_starROU_le C hneg limits s yHub f i z8
    have hE_card : ∀ i, (starROE2 C limits s f i).card ≤ starAllKeysEROGen C limits i :=
      fun i => card_starROE2_le C limits s f i
    have hSAj_card : SAj.card ≤ starAllKeysTROGen C limits g0 * (q ^ 255) ^ 8 := by
      unfold SAj starAllKeysTROGen
      rw [Finset.sum_mul]
      refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_mul]
      refine card_biUnion_le.trans (sum_le_sum fun j hj => ?_)
      have hij : j ≠ i := (mem_filter.mp hj).2
      split_ifs with h0
      · exact card_star_triple_lift_plain_ro hij
          (fun yGi => crossAjT C (tagV2SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub yGi)
          _ (fun yGi => card_crossAjT_le C hneg (tagV2SlotDepth limits i (.a j))
              (s (f i)) (s (f j)) yHub yGi)
      · push Not at h0
        exact card_star_triple_lift_peel_ro hij (Ne.symm h0.1) (Ne.symm h0.2)
          (fun yGi => crossAjT C (tagV2SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub yGi)
          _ (fun yGi => card_crossAjT_le C hneg (tagV2SlotDepth limits i (.a j))
              (s (f i)) (s (f j)) yHub yGi)
          (starROU C limits s yHub f g0) (starAllKeysUROGen C limits g0) (hU_card g0)
    have hSMain_card := card_star_main_ro (starROU C limits s yHub f) (starAllKeysUROGen C limits) hU_card
    have hSExc_card : (univ.biUnion SExc).card ≤
        (∑ k : Fin 8,
          (∏ m : Fin 8, if m < k then starAllKeysUROGen C limits (π m) else 1) *
          starAllKeysEROGen C limits (π k) * q ^ (15 - 2 * k.val)) * (q ^ 255) ^ 8 := by
      rw [Finset.sum_mul]
      exact card_biUnion_le.trans (sum_le_sum fun k _ =>
        card_star_exc_step_ro π (starROU C limits s yHub f) (starROE2 C limits s f)
          (starAllKeysUROGen C limits) (starAllKeysEROGen C limits) hU_card hE_card k)
    calc (univ.filter fun p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q) =>
            StarAllKeysForF C limits s yHub p.2 f p.1).card
        ≤ (SMain ∪ univ.biUnion SExc ∪ SAj).card := card_le_card hsplit
      _ ≤ SMain.card + (univ.biUnion SExc).card + SAj.card :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ (q * (∏ i : Fin 8, starAllKeysUROGen C limits i)) * (q ^ 255) ^ 8 +
          (∑ k : Fin 8,
            (∏ m : Fin 8, if m < k then starAllKeysUROGen C limits (π m) else 1) *
            starAllKeysEROGen C limits (π k) * q ^ (15 - 2 * k.val)) * (q ^ 255) ^ 8 +
          starAllKeysTROGen C limits g0 * (q ^ 255) ^ 8 :=
          Nat.add_le_add (Nat.add_le_add hSMain_card hSExc_card) hSAj_card
      _ = _ := by ring
  exact card_star_ro_validF_biUnion G Tg (StarAllKeysROEvent C limits s yHub G Tg)
    (fun f p => StarAllKeysForF C limits s yHub p.2 f p.1) (fun _ h => h) _ hperF

end StarCrossKeyRO

/-! ### Section 5c: Secp256k1 RO-Averaged All-16-Key Bound for `tags-80-v2` (`< 2^(-79.9988)`) -/

section AllKeysROSecp80

/-- Single-sighash (`v = 1`) exceptional count `16 K_D + 48 J_D` on secp256k1. -/
def exc1Secp (D : ℕ) : ℕ :=
  16 * PQSB.KDc PQSB.secpQ D + 48 * PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) D

/-- Smith-optimal RO-averaged peeling permutation `π = ![7, 4, 6, 3, 5, 2, 1, 0]` for
`tags-80-v2`. -/
def tagV2AllKeysROPerm : Fin 8 ≃ Fin 8 where
  toFun := ![7, 4, 6, 3, 5, 2, 1, 0]
  invFun := ![7, 6, 5, 3, 1, 4, 2, 0]
  left_inv := by decide
  right_inv := by decide

/-- RO-averaged per-gate uniform upper bound `u_ro(i)` for `tags-80-v2`. -/
def tagV2AllKeysURO (i : Fin 8) : ℕ :=
  let diA := tagV2SlotDepth tagV2D80 i (.a i)
  let uBase :=
    4 * PQSB.Lmax (tagV2D80 i - 28) +
    4 * PQSB.Lmax (tagV2D80 i - 40) +
    (3 + 4 * PQSB.Lmax (diA - 40) +
      255 * 2 * (16 * (PQSB.secpP - PQSB.secpQ) + 3 * PQSB.Lmax ((diA - 7) / 2))) +
    255 +
    ∑ j : Fin 8,
      if j ≠ i ∧ tagV2SlotDepth tagV2D80 i (.b j) ≤ 63 then
        8 + 4 * PQSB.Lmax (tagV2SlotDepth tagV2D80 i (.b j) - 40)
      else 0
  let eVne1 :=
    exc1Secp (tagV2D80 i) +
    ∑ j : Fin 8,
      if j ≠ i ∧ tagV2SlotDepth tagV2D80 i (.b j) ≤ 63 then
        exc1Secp (tagV2SlotDepth tagV2D80 i (.b j))
      else 0
  uBase * PQSB.secpQ + 255 * eVne1

/-- RO-averaged per-gate `v = 1, x ∉ {±r}` pair upper bound `e_ro(i)` for `tags-80-v2`. -/
def tagV2AllKeysERO (i : Fin 8) : ℕ :=
  let diA := tagV2SlotDepth tagV2D80 i (.a i)
  exc1Secp (tagV2D80 i) + exc1Secp diA +
  ∑ j : Fin 8,
    if j ≠ i ∧ tagV2SlotDepth tagV2D80 i (.b j) ≤ 63 then
      exc1Secp (tagV2SlotDepth tagV2D80 i (.b j))
    else 0

/-- RO-averaged 3-variable cross-key `A_j` (`j ≠ i`) numerator peeled on gate `g0 = 7`. -/
def tagV2AllKeysTRO : ℕ :=
  ∑ i : Fin 8, ∑ j : Fin 8,
    if j ≠ i then
      let d := tagV2SlotDepth tagV2D80 i (.a j)
      let base := 16 * PQSB.Lmax (d - 28) + 16 * PQSB.Lmax (d - 40) + genOtherSecp d
      if i = tagV2AllKeysROPerm 0 ∨ j = tagV2AllKeysROPerm 0 then base * PQSB.secpQ ^ 15
      else base * tagV2AllKeysURO (tagV2AllKeysROPerm 0) * PQSB.secpQ ^ 13
    else 0

/-- Total RO-averaged unconditional all-16-key numerator for `tags-80-v2` (divided by `secpQ^17`
after cancelling `(secpQ^255)^8`). -/
def tagV2AllKeysRONum : ℕ :=
  PQSB.secpQ * (∏ i : Fin 8, tagV2AllKeysURO i) +
  (∑ k : Fin 8,
    (∏ m : Fin 8, if m < k then tagV2AllKeysURO (tagV2AllKeysROPerm m) else 1) *
    tagV2AllKeysERO (tagV2AllKeysROPerm k) * PQSB.secpQ ^ (15 - 2 * k.val)) +
  tagV2AllKeysTRO

/-- Scaled rational certificate helper: `N * 2^S < R * D` and `R^k * 2^e < (2^S)^k` imply
`(N / D)^k * 2^e < 1` without raising `D` to the `k`-th power in kernel reduction. -/
theorem ratio_pow_lt_one_of_scaled {N D R S k e : ℕ} (hD : 0 < D) (hk : 0 < k)
    (h1 : N * 2 ^ S < R * D) (h2 : R ^ k * 2 ^ e < (2 ^ S) ^ k) :
    ((N : ℚ) / (D : ℚ)) ^ k * (2 : ℚ) ^ e < 1 := by
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have h2Spos : (0 : ℚ) < (2 ^ S : ℕ) := by positivity
  have hlt1 : (N : ℚ) / (D : ℚ) < (R : ℚ) / ((2 ^ S : ℕ) : ℚ) := by
    rw [div_lt_div_iff₀ hDpos h2Spos]
    exact_mod_cast h1
  have hpow : ((N : ℚ) / (D : ℚ)) ^ k < ((R : ℚ) / ((2 ^ S : ℕ) : ℚ)) ^ k :=
    pow_lt_pow_left₀ hlt1 (div_nonneg (Nat.cast_nonneg N) hDpos.le) hk.ne'
  have hlt2 : ((R : ℚ) / ((2 ^ S : ℕ) : ℚ)) ^ k * (2 : ℚ) ^ e < 1 := by
    have h2' := PQSB.ratio_pow_lt_one (a := R) (b := 2 ^ S) (k := k) (e := e) (by positivity) h2
    exact h2'
  have h2epos : (0 : ℚ) < (2 : ℚ) ^ e := by positivity
  exact lt_trans (mul_lt_mul_of_pos_right hpow h2epos) hlt2

set_option maxRecDepth 200000 in
/-- Kernel-checked scaled bound for `tags-80-v2` RO-averaged all-16-key numerator:
`tagV2AllKeysRONum / secpQ^17 < 1074610225 / 2^110 ≈ 2^(-79.998834)`. -/
theorem tagV2AllKeysRO_scaled :
    tagV2AllKeysRONum * 2 ^ 110 < 1074610225 * PQSB.secpQ ^ 17 := by decide +kernel

set_option maxRecDepth 200000 in
/-- Kernel-checked bit-security certificates for `tags-80-v2` RO-averaged bound:
`< 2^(-79.998)` (`α^1000 * 2^79998 < 1`) and `< 2^(-79.9988)` (`α^10000 * 2^799988 < 1`). -/
theorem tagV2AllKeysRO_target_79 :
    1074610225 ^ 1000 * 2 ^ 79998 < (2 ^ 110) ^ 1000 ∧
    1074610225 ^ 10000 * 2 ^ 799988 < (2 ^ 110) ^ 10000 := by decide +kernel

theorem tagV2AllKeysRO_ratio_lt :
    ((tagV2AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 17) ^ 1000 * 2 ^ 79998 < 1 ∧
    ((tagV2AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 17) ^ 10000 * 2 ^ 799988 < 1 := by
  have hD : 0 < PQSB.secpQ ^ 17 := pow_pos PQSB.secpQ_pos 17
  have hcast : ((PQSB.secpQ ^ 17 : ℕ) : ℚ) = (PQSB.secpQ : ℚ) ^ 17 := by push_cast; rfl
  rw [← hcast]
  exact ⟨ratio_pow_lt_one_of_scaled hD (by decide) tagV2AllKeysRO_scaled tagV2AllKeysRO_target_79.1,
         ratio_pow_lt_one_of_scaled hD (by decide) tagV2AllKeysRO_scaled tagV2AllKeysRO_target_79.2⟩

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **RO-averaged unconditional all-16-key secp256k1 density bound for `tags-80-v2`** (NO `hdiff`
hypothesis): for any `μ ≤ 1` disclosure `(G, Tg)` on a 114-commitment bank, distinct low-S
scalars, and any fixed `yHub`, the `(z, yGate)` pairs admitting ANY slot assignment have
cardinality at most `tagV2AllKeysRONum * (secpQ^255)^8`, hence density `< 2^(-79.9988)`. -/
theorem star_allkeys_tags80v2_ro_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 114 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 114, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod PQSB.secpQ)
    (G Tg : Finset (Fin 114)) (hA : PQSB.tagV2ArrangementCount 114 G Tg ≤ 1) :
    (univ.filter (StarAllKeysROEvent C tagV2D80 s yHub G Tg)).card
      ≤ tagV2AllKeysRONum * (PQSB.secpQ ^ 255) ^ 8 := by
  have hfr := C.fiber_r PQSB.secpQ_ne_two (by rw [hc, hr]; exact PQSB.secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, PQSB.neg_r_val C hr]; exact PQSB.secpR_ge.2
  have hqle : PQSB.secpQ ≤ 2 ^ 256 := PQSB.secpQ_range.2.le
  have hcq : PQSB.secpP - PQSB.secpQ ≤ PQSB.secpQ := by decide +kernel
  have he28 : ∀ d : ℕ, d - 7 - derLen C.r.val = d - 28 := fun d => by
    rw [hr, PQSB.derLen_secpR]; omega
  have he40 : ∀ d : ℕ, d - 7 - derLen (-C.r).val = d - 40 := fun d => by
    rw [PQSB.neg_r_val C hr, PQSB.derLen_secpQ_sub_secpR]; omega
  have hKD : ∀ d : ℕ, PQSB.KD PQSB.secpQ d = PQSB.KDc PQSB.secpQ d := fun d =>
    PQSB.KD_eq_KDc hqle d
  have hJD : ∀ d : ℕ, PQSB.JD PQSB.secpQ (PQSB.secpP - PQSB.secpQ) d =
      PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) d :=
    fun d => PQSB.JD_eq_JDc hqle hcq d
  have hD59 : ∀ i : Fin 8, tagV2D80 i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i : Fin 8, 2 * PQSB.Lmax (tagV2D80 i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [he28]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star_allkeys_ro_gen C PQSB.secpQ_ne_two hfr hneg tagV2D80 hL tagV2AllKeysROPerm
    s hs_dist yHub G Tg
  have hU_eq : ∀ i, starAllKeysUROGen C tagV2D80 i = tagV2AllKeysURO i := fun i => by
    simp only [starAllKeysUROGen, tagV2AllKeysURO, exc1Secp, he28, he40, hc, hKD, hJD]
  have hE_eq : ∀ i, starAllKeysEROGen C tagV2D80 i = tagV2AllKeysERO i := fun i => by
    simp only [starAllKeysEROGen, tagV2AllKeysERO, exc1Secp, hc, hKD, hJD]
  have hT_eq : starAllKeysTROGen C tagV2D80 (tagV2AllKeysROPerm 0) = tagV2AllKeysTRO := by
    simp only [starAllKeysTROGen, tagV2AllKeysTRO, genOtherSecp, he28, he40, hc, hKD, hJD, hU_eq]
  simp only [hU_eq, hE_eq, hT_eq] at h1
  calc _ ≤ PQSB.tagV2ArrangementCount 114 G Tg * (tagV2AllKeysRONum * (PQSB.secpQ ^ 255) ^ 8) := h1
    _ ≤ 1 * (tagV2AllKeysRONum * (PQSB.secpQ ^ 255) ^ 8) := Nat.mul_le_mul_right _ hA
    _ = tagV2AllKeysRONum * (PQSB.secpQ ^ 255) ^ 8 := one_mul _

end AllKeysROSecp80

end PQSB.Script

