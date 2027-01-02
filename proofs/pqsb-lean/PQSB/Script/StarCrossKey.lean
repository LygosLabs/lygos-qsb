/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Cross-Key Lemma 1 algebraic bounds and RO-averaged `v ≠ 1` tightening for star-topology
`OP_SIZE OP_PICK` locks (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`):

1. `starMatchedU`: fixed-hub slice of the distance predicate `DistPred L (2 * (z_hub - z_i)) s`.
2. Cross-Key Lemma 1 over abstract `CurveData q E`:
   * `fiber_two_points`: two nonzero points in an `x`-fiber (`C.c ≤ x.val`) are equal or opposites;
   * `crossB_imp` / `card_crossBU_le` / `card_crossBE_le`: `pk_i = B_j` (`j ≠ i`, distinct `s_i ≠ ± s_j`);
   * `crossAi_imp` / `card_crossAiU_le` / `card_crossAiE_le`: `pk_i = A_i` (`∀ v ≠ 1, yHub v ≠ yGate i v`);
   * `crossAj_imp` / `card_crossAjT_le`: `pk_i = A_j` (`j ≠ i`, 3-variable triple bound).
3. RO-averaged `v ≠ 1` helpers (`pinCoord`, `badHubGateEq`, `crossBE_v1`, `pairVne1RO`,
   `crossAiURO`, `relaxed_imp_ro`, `crossB_imp_ro`) and scaled rational certificate helper
   `ratio_pow_lt_one_of_scaled`.
-/
module

public import PQSB.Params
public import PQSB.PinsParams
public import PQSB.Alpha

@[expose] public section

set_option exponentiation.threshold 600
set_option linter.concreteInstances false

namespace PQSB.Script

open Finset

/-! ### Section 1: Fixed-hub slice for matched-key distance predicates -/

section StarMatched

variable {q : ℕ} [Fact q.Prime]

/-- Fixed-hub slice of the distance predicate `DistPred L (2 * (zHub - z_i)) s`:
`z_i = zHub - 2⁻¹ * d` for `d ∈ accSet q L s`, so cardinality is at most `4 * L`. -/
noncomputable def starMatchedU (L : ℕ) (s : ZMod q) (zHub : ZMod q) : Finset (ZMod q) :=
  (accSet q L s).image fun d => zHub - (2⁻¹ : ZMod q) * d

theorem card_starMatchedU_le (L : ℕ) (s zHub : ZMod q) :
    (starMatchedU L s zHub).card ≤ 4 * L :=
  card_image_le.trans (card_accSet_le q L s)

theorem mem_starMatchedU_of_distPred {L : ℕ} (hq : q ≠ 2) (hL : 2 * L < q) {s zHub zi : ZMod q}
    (h : DistPred L (2 * (zHub - zi)) s) :
    zi ∈ starMatchedU L s zHub := by
  have h2 := two_ne_zero_zmod hq
  rw [starMatchedU, mem_image]
  refine ⟨2 * (zHub - zi), (distPred_iff_mem_accSet hL _ _).mp h, ?_⟩
  have hmul : (2⁻¹ : ZMod q) * (2 * (zHub - zi)) = zHub - zi := by
    rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  rw [hmul]; ring

end StarMatched

/-! ### Section 2: Cross-Key Lemma 1 over Abstract `CurveData q E` -/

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
`T_i` (depth `≤ D`) under `B_j` at `dig yGate v z_i`, while Hub verifies `Σ_j` under `B_j`
at `zHub` and `T_i` under `A_i` at `dig yHub v zHub`. -/
def CrossKeyBAccepts (D : ℕ) (si sj : ZMod q) (yHub yGate : Fin 256 → ZMod q)
    (zHub zi : ZMod q) : Prop :=
  ∃ (Ai Bj : E) (x t : ℕ) (v : Fin 256),
    0 < x ∧ x < q ∧ 0 < t ∧ t < q ∧ derLen x + derLen t + 7 ≤ D ∧
    ECV C.G C.xc Ai zi C.r si ∧
    ECV C.G C.xc Bj zHub C.r sj ∧
    ECV C.G C.xc Bj (dig yGate v zi) (x : ZMod q) (t : ZMod q) ∧
    ECV C.G C.xc Ai (dig yHub v zHub) (x : ZMod q) (t : ZMod q)

/-- Fixed-hub uniform set for `CrossKeyBAccepts` (`v = 1, x = ±r`). -/
noncomputable def crossBU (D : ℕ) (si sj zHub : ZMod q) : Finset (ZMod q) :=
  ((signs q ×ˢ signs q).image fun ef =>
    zHub - (4⁻¹ : ZMod q) * (ef.2 * sj - ef.1 * si)) ∪
  ((sumsNeg C D si).image fun sm => sm - zHub)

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

theorem card_crossBU_le (hneg : C.c ≤ (-C.r).val) (D : ℕ) (si sj zHub : ZMod q) :
    (crossBU C D si sj zHub).card ≤ 8 + 4 * Lmax (D - 7 - derLen (-C.r).val) := by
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
      zHub - (4⁻¹ : ZMod q) * (ef.2 * sj - ef.1 * si)).card ≤ 8 := by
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
`(zHub, zi)` lands in `crossBU` (uniform per `zHub`) or `crossBE` (pair-counted). -/
theorem crossB_imp (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {D : ℕ} {si sj : ZMod q} (hne1 : si ≠ sj) (hne2 : si ≠ -sj)
    {yHub yGate : Fin 256 → ZMod q} {zHub zi : ZMod q}
    (h : CrossKeyBAccepts C D si sj yHub yGate zHub zi) :
    zi ∈ crossBU C D si sj zHub ∨ (zHub, zi) ∈ crossBE C D si sj yHub yGate := by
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
      have h4' : zHub • C.G + C.r • Ai = (a * (t : ZMod q)) • C.R := by
        rw [h4, hUa, smul_smul, mul_comm]
      have h3' : zi • C.G + C.r • Bj = (b * (t : ZMod q)) • C.R := by
        rw [h3, hVb, smul_smul, mul_comm]
      have eqA : 2 * (zHub - zi) + e * si = a * (t : ZMod q) := fixed_r_relation C hq h1 h4'
      have eqB : 2 * (zHub - zi) + b * (t : ZMod q) = f * sj := by
        have h' := fixed_r_relation C hq h3' h2
        linear_combination h'
      have h2ne := two_ne_zero_zmod hq
      have h4ne : (4 : ZMod q) ≠ 0 := by
        have : (4 : ZMod q) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2ne h2ne
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · have h4z : 4 * (zHub - zi) = f * sj - e * si := by linear_combination eqA + eqB
        have hzi : zi = zHub - (4⁻¹ : ZMod q) * (f * sj - e * si) := by
          rw [← h4z]
          have : (4⁻¹ : ZMod q) * (4 * (zHub - zi)) = zHub - zi := by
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
      · have h4z : 4 * (zHub - zi) = f * sj - e * si := by linear_combination eqA + eqB
        have hzi : zi = zHub - (4⁻¹ : ZMod q) * (f * sj - e * si) := by
          rw [← h4z]
          have : (4⁻¹ : ZMod q) * (4 * (zHub - zi)) = zHub - zi := by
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
        have hsum : (zHub + zi) • C.G = (t : ZMod q) • U + (e * si) • C.R := by
          linear_combination (norm := module) h4 + h1
        have hsum' : zHub + zi = C.coord ((t : ZMod q) • U + (e * si) • C.R) := by
          rw [← hsum, C.coord_smul]
        have hmem : zHub + zi ∈ sumsNeg C D si := by
          unfold sumsNeg; rw [mem_image]
          exact ⟨(t, U, e), by simp only [mem_product, mem_Icc]; exact ⟨⟨ht0, htL⟩, hUfib, hsign e he⟩,
            hsum'.symm⟩
        rw [crossBU, mem_union]
        exact Or.inr (mem_image.mpr ⟨zHub + zi, hmem, by ring⟩)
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
(depth `≤ D`) under `A_i` at `dig yGate v z_i`, while Hub verifies `T_i` under `A_i` at
`dig yHub v zHub`. -/
def CrossKeyAiAccepts (D : ℕ) (si : ZMod q) (yHub yGate : Fin 256 → ZMod q)
    (zHub zi : ZMod q) : Prop :=
  ∃ (Ai : E) (x t : ℕ) (v : Fin 256),
    0 < x ∧ x < q ∧ 0 < t ∧ t < q ∧ derLen x + derLen t + 7 ≤ D ∧
    ECV C.G C.xc Ai zi C.r si ∧
    ECV C.G C.xc Ai (dig yGate v zi) (x : ZMod q) (t : ZMod q) ∧
    ECV C.G C.xc Ai (dig yHub v zHub) (x : ZMod q) (t : ZMod q)

/-- Fixed-hub uniform set for `CrossKeyAiAccepts`, covering `(v = 1, x = ±r)` and `v ≠ 1`
(under `∀ v ≠ 1, yHub v ≠ yGate v`). -/
noncomputable def crossAiU (D : ℕ) (si : ZMod q) (yHub yGate : Fin 256 → ZMod q)
    (zHub : ZMod q) : Finset (ZMod q) :=
  ({zHub, zHub - si, zHub + si} : Finset (ZMod q)) ∪
  ((sumsNeg C D si).image fun sm => sm - zHub) ∪
  (((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
    (signs q).biUnion fun e =>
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
            / (x : ZMod q)))

/-- Non-uniform pair set for `CrossKeyAiAccepts` (`v = 1, x ∉ {±r}`). -/
noncomputable def crossAiE (D : ℕ) (si : ZMod q) : Finset (ZMod q × ZMod q) :=
  (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image fun idx4 =>
    let zi := cval C si p.1 p.2 idx4.1 idx4.2.2.2 / (C.r - (p.1 : ZMod q))
    let zHub := (cval C si p.1 p.2 idx4.1 idx4.2.2.1 + (p.1 : ZMod q) * zi) / C.r
    (zHub, zi)

theorem card_crossAiE_le (D : ℕ) (si : ZMod q) :
    (crossAiE C D si).card ≤ 16 * KD q D + 48 * JD q C.c D :=
  card_image_idx_le C _ D

theorem card_crossAiU_le (hneg : C.c ≤ (-C.r).val) (D : ℕ) (si : ZMod q)
    (yHub yGate : Fin 256 → ZMod q) (zHub : ZMod q) :
    (crossAiU C D si yHub yGate zHub).card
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
  have h3 : ({zHub, zHub - si, zHub + si} : Finset (ZMod q)).card ≤ 3 :=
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
  have h2 : ((sumsNeg C D si).image fun sm => sm - zHub).card ≤ 4 * Lmax (D - 7 - derLen (-C.r).val) :=
    card_image_le.trans hsums
  have hu : (crossAiU C D si yHub yGate zHub).card ≤
      (({zHub, zHub - si, zHub + si} : Finset (ZMod q)) ∪
        ((sumsNeg C D si).image fun sm => sm - zHub)).card +
      (((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
        (signs q).biUnion fun e => inner v e).card :=
    card_union_le _ _
  have hu2 := card_union_le
    ({zHub, zHub - si, zHub + si} : Finset (ZMod q))
    ((sumsNeg C D si).image fun sm => sm - zHub)
  omega

/-- **Cross-Key Lemma 1 (`A_i`):** when `∀ v ≠ 1, yHub v ≠ yGate v`, every accepting `(zHub, zi)`
lands in `crossAiU` (uniform per `zHub`) or `crossAiE` (`v = 1, x ∉ {±r}`). -/
theorem crossAi_imp (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {D : ℕ} {si : ZMod q} {yHub yGate : Fin 256 → ZMod q}
    (hdiff : ∀ v : Fin 256, v ≠ 1 → yHub v ≠ yGate v)
    {zHub zi : ZMod q}
    (h : CrossKeyAiAccepts C D si yHub yGate zHub zi) :
    zi ∈ crossAiU C D si yHub yGate zHub ∨ (zHub, zi) ∈ crossAiE C D si := by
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
      have h4' : zHub • C.G + C.r • Ai = (a * (t : ZMod q)) • C.R := by
        rw [h4, hUa, smul_smul, mul_comm]
      have h3' : zi • C.G + C.r • Ai = (b * (t : ZMod q)) • C.R := by
        rw [h3, hVb, smul_smul, mul_comm]
      have eq1 : 2 * (zHub - zi) + e * si = a * (t : ZMod q) := fixed_r_relation C hq h1 h4'
      have eq2 : e * si = b * (t : ZMod q) := by
        have h' := fixed_r_relation C hq h1 h3'
        linear_combination h'
      have h2ne := two_ne_zero_zmod hq
      have hmem3 : zi ∈ ({zHub, zHub - si, zHub + si} : Finset (ZMod q)) := by
        simp only [mem_insert, mem_singleton]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases he with rfl | rfl
        · left; have : 2 * (zHub - zi) = 0 := by linear_combination eq1 - eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · left; have : 2 * (zHub - zi) = 0 := by linear_combination eq1 - eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · right; right; have : 2 * (zHub - zi + si) = 0 := by linear_combination eq1 + eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · right; left; have : 2 * (zHub - zi - si) = 0 := by linear_combination eq1 + eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · right; right; have : 2 * (zHub - zi + si) = 0 := by linear_combination eq1 + eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · right; left; have : 2 * (zHub - zi - si) = 0 := by linear_combination eq1 + eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · left; have : 2 * (zHub - zi) = 0 := by linear_combination eq1 - eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
        · left; have : 2 * (zHub - zi) = 0 := by linear_combination eq1 - eq2
          have := mul_eq_zero.mp this |>.resolve_left h2ne; linear_combination -this
      rw [crossAiU, mem_union, mem_union]
      exact Or.inl (Or.inl hmem3)
    · by_cases hxnr : (x : ZMod q) = -C.r
      · left
        have hxval : x = (-C.r).val := by rw [← hxnr, ZMod.val_cast_of_lt hxq]
        have htL : t ≤ Lmax (D - 7 - derLen (-C.r).val) := by
          rw [← hxval]; exact le_Lmax_of_len ht0 hlen
        rw [hxnr] at h4 hUfib
        have hsum : (zHub + zi) • C.G = (t : ZMod q) • U + (e * si) • C.R := by
          linear_combination (norm := module) h4 + h1
        have hsum' : zHub + zi = C.coord ((t : ZMod q) • U + (e * si) • C.R) := by
          rw [← hsum, C.coord_smul]
        have hmem : zHub + zi ∈ sumsNeg C D si := by
          unfold sumsNeg; rw [mem_image]
          exact ⟨(t, U, e), by simp only [mem_product, mem_Icc]; exact ⟨⟨ht0, htL⟩, hUfib, hsign e he⟩,
            hsum'.symm⟩
        rw [crossAiU, mem_union, mem_union]
        exact Or.inl (Or.inr (mem_image.mpr ⟨zHub + zi, hmem, by ring⟩))
      · right
        have c1 := cval_eq C h1 h4
        have c2 := cval_eq C h1 h3
        have hrx : C.r - (x : ZMod q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hxr)
        have hzi : cval C si x t e V / (C.r - (x : ZMod q)) = zi := by
          rw [← c2, div_eq_iff hrx]; ring
        have hzHub : (cval C si x t e U + (x : ZMod q) * zi) / C.r = zHub := by
          rw [← c1, div_eq_iff hr_ne]; ring
        have hi : (e, e, U, V) ∈ idx C (x : ZMod q) := by
          simp only [idx, mem_product]; exact ⟨hsign e he, hsign e he, hUfib, hVfib⟩
        unfold crossAiE
        rw [mem_biUnion]
        refine ⟨(x, t), hp, mem_image.mpr ⟨(e, e, U, V), hi, ?_⟩⟩
        simp only [Prod.mk.injEq]
        rw [hzi, hzHub]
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
`z_j`, and Hub verifies `T_i` under `A_i` at `dig yHub v zHub`. -/
def CrossKeyAjAccepts (D : ℕ) (si sj : ZMod q) (yHub yGate : Fin 256 → ZMod q)
    (zHub zi zj : ZMod q) : Prop :=
  ∃ (Ai Aj : E) (x t : ℕ) (v : Fin 256),
    0 < x ∧ x < q ∧ 0 < t ∧ t < q ∧ derLen x + derLen t + 7 ≤ D ∧
    ECV C.G C.xc Ai zi C.r si ∧
    ECV C.G C.xc Aj zj C.r sj ∧
    ECV C.G C.xc Aj (dig yGate v zi) (x : ZMod q) (t : ZMod q) ∧
    ECV C.G C.xc Ai (dig yHub v zHub) (x : ZMod q) (t : ZMod q)

noncomputable def crossAjT1 (D : ℕ) (si sj : ZMod q) :
    Finset (ZMod q × ZMod q × ZMod q) :=
  ((univ : Finset (ZMod q)) ×ˢ Icc 1 (Lmax (D - 7 - derLen C.r.val)) ×ˢ
    signs q ×ˢ signs q ×ˢ signs q ×ˢ signs q).image (fun w =>
    let zHub := w.1; let t := w.2.1
    let a := w.2.2.1; let b := w.2.2.2.1; let e := w.2.2.2.2.1; let f := w.2.2.2.2.2
    let zi := zHub - (2⁻¹ : ZMod q) * (a * (t : ZMod q) - e * si)
    let zj := zi - (2⁻¹ : ZMod q) * (b * (t : ZMod q) - f * sj)
    (zHub, zi, zj))

noncomputable def crossAjT2 (D : ℕ) (si sj : ZMod q) :
    Finset (ZMod q × ZMod q × ZMod q) :=
  ((univ : Finset (ZMod q)) ×ˢ Icc 1 (Lmax (D - 7 - derLen (-C.r).val)) ×ˢ
    C.fib (-C.r) ×ˢ C.fib (-C.r) ×ˢ signs q ×ˢ signs q).image (fun w =>
    let zHub := w.1; let t := w.2.1
    let U := w.2.2.1; let V := w.2.2.2.1; let e := w.2.2.2.2.1; let f := w.2.2.2.2.2
    let zi := C.coord ((t : ZMod q) • U + (e * si) • C.R) - zHub
    let zj := C.coord ((t : ZMod q) • V + (f * sj) • C.R) - zi
    (zHub, zi, zj))

noncomputable def crossAjT3 (D : ℕ) (si sj : ZMod q) :
    Finset (ZMod q × ZMod q × ZMod q) :=
  (univ : Finset (ZMod q)).biUnion fun zHub =>
    (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image fun idx4 =>
      let zi := (C.r * zHub - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)
      let zj := (C.r * zi - cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / (p.1 : ZMod q)
      (zHub, zi, zj)

noncomputable def crossAjT4 (D : ℕ) (si sj : ZMod q) (yHub yGate : Fin 256 → ZMod q) :
    Finset (ZMod q × ZMod q × ZMod q) :=
  (univ : Finset (ZMod q)).biUnion fun zHub =>
    ((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
      (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image fun idx4 =>
        let zi := (C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)
        let zj := (C.r * yGate v - cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / (p.1 : ZMod q)
        (zHub, zi, zj)

/-- Triple set `(zHub, zi, zj)` for `CrossKeyAjAccepts`. -/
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
    calc _ ≤ ∑ zHub : ZMod q, ((pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image _).card :=
          card_biUnion_le
      _ ≤ ∑ _zHub : ZMod q, (16 * KD q D + 48 * JD q C.c D) :=
          sum_le_sum fun zHub _ => hcard_idx_triple _
      _ = (16 * KD q D + 48 * JD q C.c D) * q := by
          rw [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm]
  have h4 : (crossAjT4 C D si sj yHub yGate).card ≤ 255 * (16 * KD q D + 48 * JD q C.c D) * q := by
    unfold crossAjT4
    calc _ ≤ ∑ zHub : ZMod q, (((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
            (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image _).card := card_biUnion_le
      _ ≤ ∑ _zHub : ZMod q, (255 * (16 * KD q D + 48 * JD q C.c D)) := by
          apply sum_le_sum; intro zHub _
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

/-- **Cross-Key Lemma 1 (`A_j`, `j ≠ i`):** every accepting triple `(zHub, zi, zj)` belongs to
`crossAjT`. -/
theorem crossAj_imp (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {D : ℕ} {si sj : ZMod q} {yHub yGate : Fin 256 → ZMod q} {zHub zi zj : ZMod q}
    (h : CrossKeyAjAccepts C D si sj yHub yGate zHub zi zj) :
    (zHub, zi, zj) ∈ crossAjT C D si sj yHub yGate := by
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
      have h4' : zHub • C.G + C.r • Ai = (a * (t : ZMod q)) • C.R := by
        rw [h4, hUa, smul_smul, mul_comm]
      have h3' : zi • C.G + C.r • Aj = (b * (t : ZMod q)) • C.R := by
        rw [h3, hVb, smul_smul, mul_comm]
      have eq1 : 2 * (zHub - zi) = a * (t : ZMod q) - e * si := by
        have := fixed_r_relation C hq h1 h4'; linear_combination this
      have eq2 : 2 * (zi - zj) = b * (t : ZMod q) - f * sj := by
        have := fixed_r_relation C hq h2 h3'; linear_combination this
      have hzi : zHub - (2⁻¹ : ZMod q) * (a * (t : ZMod q) - e * si) = zi := by
        rw [← eq1, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]; ring
      have hzj : zi - (2⁻¹ : ZMod q) * (b * (t : ZMod q) - f * sj) = zj := by
        rw [← eq2, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]; ring
      rw [crossAjT, mem_union, mem_union, mem_union]
      left; left; left
      unfold crossAjT1
      rw [mem_image]
      refine ⟨(zHub, t, a, b, e, f), by
        simp only [mem_product, mem_univ, mem_Icc, true_and]
        exact ⟨⟨ht0, htL⟩, hsign a ha, hsign b hb, hsign e he, hsign f hf⟩, ?_⟩
      simp only [Prod.mk.injEq]
      rw [hzi, hzj]; exact ⟨trivial, rfl, rfl⟩
    · by_cases hxnr : (x : ZMod q) = -C.r
      · have hxval : x = (-C.r).val := by rw [← hxnr, ZMod.val_cast_of_lt hxq]
        have htL : t ≤ Lmax (D - 7 - derLen (-C.r).val) := by
          rw [← hxval]; exact le_Lmax_of_len ht0 hlen
        rw [hxnr] at h3 h4 hUfib hVfib
        have hsum1 : (zHub + zi) • C.G = (t : ZMod q) • U + (e * si) • C.R := by
          linear_combination (norm := module) h4 + h1
        have hsum2 : (zi + zj) • C.G = (t : ZMod q) • V + (f * sj) • C.R := by
          linear_combination (norm := module) h3 + h2
        have hc1 : C.coord ((t : ZMod q) • U + (e * si) • C.R) = zHub + zi := by
          rw [← hsum1, C.coord_smul]
        have hc2 : C.coord ((t : ZMod q) • V + (f * sj) • C.R) = zi + zj := by
          rw [← hsum2, C.coord_smul]
        rw [crossAjT, mem_union, mem_union, mem_union]
        left; left; right
        unfold crossAjT2
        rw [mem_image]
        refine ⟨(zHub, t, U, V, e, f), by
          simp only [mem_product, mem_univ, mem_Icc, true_and]
          exact ⟨⟨ht0, htL⟩, hUfib, hVfib, hsign e he, hsign f hf⟩, ?_⟩
        simp only [Prod.mk.injEq]
        rw [hc1, hc2]; exact ⟨trivial, by ring, by ring⟩
      · have c1 := cval_eq C h1 h4
        have c2 := cval_eq C h2 h3
        have hzi : (C.r * zHub - cval C si x t e U) / (x : ZMod q) = zi := by
          rw [← c1, div_eq_iff hx0']; ring
        have hzj : (C.r * zi - cval C sj x t f V) / (x : ZMod q) = zj := by
          rw [← c2, div_eq_iff hx0']; ring
        rw [crossAjT, mem_union, mem_union]
        left; right
        unfold crossAjT3
        rw [mem_biUnion]
        refine ⟨zHub, mem_univ _, mem_biUnion.mpr ⟨(x, t), hp, mem_image.mpr ⟨(e, f, U, V), hi, ?_⟩⟩⟩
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
    refine ⟨zHub, mem_univ _, mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩,
      mem_biUnion.mpr ⟨(x, t), hp, mem_image.mpr ⟨(e, f, U, V), hi, ?_⟩⟩⟩⟩
    simp only [Prod.mk.injEq]
    rw [hzi, hzj]; exact ⟨trivial, rfl, rfl⟩

end CrossKeyLemma1

/-! ### Section 3: Secp256k1 Exception Helpers & RO-Averaged `v ≠ 1` Tightening -/

/-- Exact secp256k1 `256 * (16 KD + 48 JD)` count at byte limit `D`. -/
def genOtherSecp (D : ℕ) : ℕ :=
  256 * (16 * PQSB.KDc PQSB.secpQ D + 48 * PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) D)

/-- Single-sighash (`v = 1`) exceptional count `16 K_D + 48 J_D` on secp256k1. -/
def exc1Secp (D : ℕ) : ℕ :=
  16 * PQSB.KDc PQSB.secpQ D + 48 * PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) D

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
  have hlt2 : ((R : ℚ) / ((2 ^ S : ℕ) : ℚ)) ^ k * (2 : ℚ) ^ e < 1 :=
    PQSB.ratio_pow_lt_one (a := R) (b := 2 ^ S) (k := k) (e := e) (by positivity) h2
  have h2epos : (0 : ℚ) < (2 : ℚ) ^ e := by positivity
  exact lt_trans (mul_lt_mul_of_pos_right hpow h2epos) hlt2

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

/-- RO-averaged `v ≠ 1` gate set for fixed `zHub`: for both matched (`si = sj`) and cross-`B_j`
(`si ≠ ±sj`) predicates, each `(v ≠ 1, x, t, e, f, U, V)` pins BOTH `z_i` and `yGate v`,
leaving `q^255` free coordinates. -/
noncomputable def pairVne1RO (D : ℕ) (si sj : ZMod q) (yHub : Fin 256 → ZMod q)
    (zHub : ZMod q) : Finset (ZMod q × (Fin 256 → ZMod q)) :=
  ((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
    (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).biUnion fun idx4 =>
      ({(C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)} : Finset (ZMod q)) ×ˢ
        pinCoord v (((p.1 : ZMod q) * zHub + cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / C.r)

theorem card_pairVne1RO_le (D : ℕ) (si sj : ZMod q) (yHub : Fin 256 → ZMod q) (zHub : ZMod q) :
    (pairVne1RO C D si sj yHub zHub).card ≤
      255 * (16 * KD q D + 48 * JD q C.c D) * q ^ 255 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  unfold pairVne1RO
  have hinner : ∀ v : Fin 256,
      ((pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).biUnion fun idx4 =>
        ({(C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)} : Finset (ZMod q)) ×ˢ
          pinCoord v (((p.1 : ZMod q) * zHub + cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / C.r)).card
      ≤ (16 * KD q D + 48 * JD q C.c D) * q ^ 255 := by
    intro v
    calc _ ≤ ∑ p ∈ pairsD q D, ((idx C (p.1 : ZMod q)).biUnion fun idx4 =>
              ({(C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)} : Finset (ZMod q)) ×ˢ
                pinCoord v (((p.1 : ZMod q) * zHub + cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / C.r)).card :=
          card_biUnion_le
      _ ≤ ∑ p ∈ pairsD q D, ((if p.1 < C.c then 64 else 16) * q ^ 255) := by
          refine sum_le_sum fun p hp => ?_
          have hlt : p.1 < q := (mem_pairsD.mp hp).1.2
          have hidx := card_idx_le C (p.1 : ZMod q)
          rw [ZMod.val_cast_of_lt hlt] at hidx
          calc _ ≤ ∑ idx4 ∈ idx C (p.1 : ZMod q),
                (({(C.r * yHub v - cval C si p.1 p.2 idx4.1 idx4.2.2.1) / (p.1 : ZMod q)} : Finset (ZMod q)) ×ˢ
                  pinCoord v (((p.1 : ZMod q) * zHub + cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / C.r)).card :=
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
              pinCoord v (((p.1 : ZMod q) * zHub + cval C sj p.1 p.2 idx4.2.1 idx4.2.2.2) / C.r)).card :=
        card_biUnion_le
    _ ≤ ∑ _v ∈ (univ : Finset (Fin 256)).erase 1, ((16 * KD q D + 48 * JD q C.c D) * q ^ 255) :=
        sum_le_sum fun v _ => hinner v
    _ = 255 * (16 * KD q D + 48 * JD q C.c D) * q ^ 255 := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
        ring

open scoped Classical in
/-- Fiber-lifted `crossAiU` over `(z_i, yGate_i)` for fixed `(yHub, zHub)`. -/
noncomputable def crossAiURO (D : ℕ) (si : ZMod q) (yHub : Fin 256 → ZMod q)
    (zHub : ZMod q) : Finset (ZMod q × (Fin 256 → ZMod q)) :=
  (univ : Finset (Fin 256 → ZMod q)).biUnion fun yG =>
    (crossAiU C D si yHub yG zHub).image fun zi => (zi, yG)

open scoped Classical in
theorem mem_crossAiURO_of_mem {D : ℕ} {si : ZMod q} {yHub yG : Fin 256 → ZMod q} {zHub zi : ZMod q}
    (h : zi ∈ crossAiU C D si yHub yG zHub) :
    (zi, yG) ∈ crossAiURO C D si yHub zHub :=
  mem_biUnion.mpr ⟨yG, mem_univ _, mem_image.mpr ⟨zi, h, rfl⟩⟩

open scoped Classical in
theorem card_crossAiURO_le (hneg : C.c ≤ (-C.r).val) (D : ℕ) (si : ZMod q)
    (yHub : Fin 256 → ZMod q) (zHub : ZMod q) :
    (crossAiURO C D si yHub zHub).card ≤
      (3 + 4 * Lmax (D - 7 - derLen (-C.r).val) +
        255 * 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2))) * q * q ^ 255 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  unfold crossAiURO
  calc _ ≤ ∑ yG : Fin 256 → ZMod q, ((crossAiU C D si yHub yG zHub).image fun zi => (zi, yG)).card :=
        card_biUnion_le
    _ ≤ ∑ _yG : Fin 256 → ZMod q,
          (3 + 4 * Lmax (D - 7 - derLen (-C.r).val) +
            255 * 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2))) :=
        sum_le_sum fun yG _ => card_image_le.trans (card_crossAiU_le C hneg D si yHub yG zHub)
    _ = q ^ 256 * (3 + 4 * Lmax (D - 7 - derLen (-C.r).val) +
          255 * 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2))) := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul]
    _ = (3 + 4 * Lmax (D - 7 - derLen (-C.r).val) +
          255 * 2 * (16 * C.c + 3 * Lmax ((D - 7) / 2))) * q * q ^ 255 := by
        have hpow : q ^ 256 = q * q ^ 255 := by ring
        rw [hpow]; ring

/-- **RO-averaged matched-gate classification:** separates `v ≠ 1` into `pairVne1RO` (uniform
per `zHub`, losing a factor `1/q` on `yGate v`) leaving only `v = 1, x ∉ {±r}` (`excGen`) in
the non-uniform pair set. -/
theorem relaxed_imp_ro (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {D : ℕ} (hL : 2 * Lmax (D - 7 - derLen C.r.val) < q)
    {s : ZMod q} {yHub yGate : Fin 256 → ZMod q} {zHub zi : ZMod q}
    (h : RelaxedAccepts C D s yHub yGate zHub zi) :
    zi ∈ starMatchedU (Lmax (D - 7 - derLen C.r.val)) s zHub ∨
    zi ∈ ((sumsNeg C D s).image fun sm => sm - zHub) ∨
    (zi, yGate) ∈ pairVne1RO C D s s yHub zHub ∨
    (zHub, zi) ∈ excGen C D s := by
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
      have h4'' : zHub • C.G + C.r • A = (a * (t : ZMod q)) • C.R := by
        rw [h4', hUa, smul_smul, mul_comm]
      exact mem_starMatchedU_of_distPred hq hL
        (distPred_of_relation hL he ha ht0 htL (fixed_r_relation C hq h1' h4''))
    · by_cases hxnr : (x : ZMod q) = -C.r
      · right; left
        have hxval : x = (-C.r).val := by rw [← hxnr, ZMod.val_cast_of_lt hxq]
        have htL : t ≤ Lmax (D - 7 - derLen (-C.r).val) := by
          rw [← hxval]; exact le_Lmax_of_len ht0 hlen
        rw [hxnr] at h4' hUfib
        have hsum : (zHub + zi) • C.G = (t : ZMod q) • U + (e * s) • C.R := by
          linear_combination (norm := module) h4' + h1'
        have hsum' : zHub + zi = C.coord ((t : ZMod q) • U + (e * s) • C.R) := by
          rw [← hsum, C.coord_smul]
        have hmem : zHub + zi ∈ sumsNeg C D s := by
          unfold sumsNeg; rw [mem_image]
          exact ⟨(t, U, e), by simp only [mem_product, mem_Icc]; exact ⟨⟨ht0, htL⟩, hUfib, hsign e he⟩,
            hsum'.symm⟩
        exact mem_image.mpr ⟨zHub + zi, hmem, by ring⟩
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
    {yHub yGate : Fin 256 → ZMod q} {zHub zi : ZMod q}
    (h : CrossKeyBAccepts C D si sj yHub yGate zHub zi) :
    zi ∈ crossBU C D si sj zHub ∨
    (zi, yGate) ∈ pairVne1RO C D si sj yHub zHub ∨
    (zHub, zi) ∈ crossBE_v1 C D si sj := by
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
      have h4' : zHub • C.G + C.r • Ai = (a * (t : ZMod q)) • C.R := by
        rw [h4, hUa, smul_smul, mul_comm]
      have h3' : zi • C.G + C.r • Bj = (b * (t : ZMod q)) • C.R := by
        rw [h3, hVb, smul_smul, mul_comm]
      have eqA : 2 * (zHub - zi) + e * si = a * (t : ZMod q) := fixed_r_relation C hq h1 h4'
      have eqB : 2 * (zHub - zi) + b * (t : ZMod q) = f * sj := by
        have h' := fixed_r_relation C hq h3' h2
        linear_combination h'
      have h2ne := two_ne_zero_zmod hq
      have h4ne : (4 : ZMod q) ≠ 0 := by
        have : (4 : ZMod q) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2ne h2ne
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · have h4z : 4 * (zHub - zi) = f * sj - e * si := by linear_combination eqA + eqB
        have hzi : zi = zHub - (4⁻¹ : ZMod q) * (f * sj - e * si) := by
          rw [← h4z]
          have : (4⁻¹ : ZMod q) * (4 * (zHub - zi)) = zHub - zi := by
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
      · have h4z : 4 * (zHub - zi) = f * sj - e * si := by linear_combination eqA + eqB
        have hzi : zi = zHub - (4⁻¹ : ZMod q) * (f * sj - e * si) := by
          rw [← h4z]
          have : (4⁻¹ : ZMod q) * (4 * (zHub - zi)) = zHub - zi := by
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
        have hsum : (zHub + zi) • C.G = (t : ZMod q) • U + (e * si) • C.R := by
          linear_combination (norm := module) h4 + h1
        have hsum' : zHub + zi = C.coord ((t : ZMod q) • U + (e * si) • C.R) := by
          rw [← hsum, C.coord_smul]
        have hmem : zHub + zi ∈ sumsNeg C D si := by
          unfold sumsNeg; rw [mem_image]
          exact ⟨(t, U, e), by simp only [mem_product, mem_Icc]; exact ⟨⟨ht0, htL⟩, hUfib, hsign e he⟩,
            hsum'.symm⟩
        rw [crossBU, mem_union]
        exact Or.inr (mem_image.mpr ⟨zHub + zi, hmem, by ring⟩)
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

end StarCrossKeyRO

end PQSB.Script
