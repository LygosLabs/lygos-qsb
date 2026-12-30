import Introspection.Script.TwoLevel.Interface

/-! Workstream W2: Division-free `ratioOK` algebra and `EpochRatioBound` transfer lemmas.

    The generic ordered-field proofs (`one_sub_pow_eq_mul_geomSum`,
    `one_add_mul_mul_one_sub_pow_le_one`, `bernoulli_epoch_ratio_of_le`,
    `epoch_ratio_mono`, `epoch_ratio_mono_size`) are ported from
    `pqsb-lean/PQSB/TwoLevelParams.lean` (Workstream W4), because
    `Paper/introspection-lean` and `pqsb-lean` are separate Lake projects. -/
namespace Introspection.Script.TwoLevel
open Finset Introspection.Script
open scoped ENNReal

section GenericOrderedField

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

omit [LinearOrder α] [IsStrictOrderedRing α] in
/-- Geometric-sum factorization `1 - (1 - p)^B = p · ∑_{k < B} (1 - p)^k`. -/
theorem one_sub_pow_eq_mul_geomSum (B : ℕ) (p : α) :
    1 - (1 - p) ^ B = p * ∑ k ∈ range B, (1 - p) ^ k := by
  induction B with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    ring

/-- For `B > 0` and `0 < p ≤ 1`, the epoch success probability `1 - (1 - p)^B` is positive. -/
theorem one_sub_pow_pos {B : ℕ} (hB : 0 < B) {p : α} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < 1 - (1 - p) ^ B := by
  have hlt : (1 - p) ^ B < 1 := by
    have h0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h1 : 1 - p < 1 := sub_lt_self 1 hp0
    exact pow_lt_one₀ h0 h1 (Nat.pos_iff_ne_zero.mp hB)
  linarith

/-- Bernoulli product bound: `(1 + B · p) · (1 - p)^B ≤ 1` for all `0 ≤ p ≤ 1`. -/
theorem one_add_mul_mul_one_sub_pow_le_one (B : ℕ) {p : α} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 + (B : α) * p) * (1 - p) ^ B ≤ 1 := by
  have hbern : 1 + (B : α) * p ≤ (1 + p) ^ B := one_add_mul_le_pow (by linarith) B
  have hnonneg : 0 ≤ (1 - p) ^ B := pow_nonneg (sub_nonneg.mpr hp1) B
  have hmul : (1 + (B : α) * p) * (1 - p) ^ B ≤ (1 + p) ^ B * (1 - p) ^ B :=
    mul_le_mul_of_nonneg_right hbern hnonneg
  have hprod : (1 + p) ^ B * (1 - p) ^ B = (1 - p ^ 2) ^ B := by
    rw [← mul_pow]; congr 1; ring
  have hbase0 : 0 ≤ 1 - p ^ 2 := by nlinarith
  have hbase1 : 1 - p ^ 2 ≤ 1 := by nlinarith
  have hpow : (1 - p ^ 2) ^ B ≤ 1 := pow_le_one₀ hbase0 hbase1
  linarith

/-- Generic Bernoulli epoch-ratio bound: `B · p ≤ (1 + B · p) · (1 - (1 - p)^B)`. -/
theorem bernoulli_epoch_ratio_le (B : ℕ) {p : α} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (B : α) * p ≤ (1 + (B : α) * p) * (1 - (1 - p) ^ B) := by
  have h := one_add_mul_mul_one_sub_pow_le_one B hp0 hp1
  linarith

/-- Crude Bernoulli bound from `p ≤ p_max`: `B · p ≤ (1 + B · p_max) · (1 - (1 - p)^B)`. -/
theorem bernoulli_epoch_ratio_of_le (B : ℕ) {p p_max : α}
    (hp0 : 0 ≤ p) (hple : p ≤ p_max) (hp1 : p_max ≤ 1) :
    (B : α) * p ≤ (1 + (B : α) * p_max) * (1 - (1 - p) ^ B) := by
  have hstep := bernoulli_epoch_ratio_le B hp0 (hple.trans hp1)
  have hden : 0 ≤ 1 - (1 - p) ^ B := by
    have : (1 - p) ^ B ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hc : 1 + (B : α) * p ≤ 1 + (B : α) * p_max := by
    have hB0 : (0 : α) ≤ B := Nat.cast_nonneg B
    nlinarith
  exact hstep.trans (mul_le_mul_of_nonneg_right hc hden)

/-- Monotonicity of the division-free epoch-ratio inequality in `p` (without assuming `0 ≤ C`). -/
theorem epoch_ratio_mono {B : ℕ} {p p_max C : α}
    (hp0 : 0 ≤ p) (hple : p ≤ p_max) (hp1 : p_max ≤ 1)
    (hbound : (B : α) * p_max ≤ C * (1 - (1 - p_max) ^ B)) :
    (B : α) * p ≤ C * (1 - (1 - p) ^ B) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  rcases Nat.eq_zero_or_pos B with rfl | hB_pos
  · simp
  have hpmax_pos : 0 < p_max := lt_of_lt_of_le hp_pos hple
  have hden_pos : 0 < 1 - (1 - p_max) ^ B := one_sub_pow_pos hB_pos hpmax_pos hp1
  have hBp_pos : 0 < (B : α) * p_max := mul_pos (Nat.cast_pos.mpr hB_pos) hpmax_pos
  have hC0 : 0 ≤ C := by
    by_contra hC
    push Not at hC
    have : C * (1 - (1 - p_max) ^ B) < 0 := mul_neg_of_neg_of_pos hC hden_pos
    linarith
  rw [one_sub_pow_eq_mul_geomSum] at hbound ⊢
  have hB_le : (B : α) ≤ C * ∑ k ∈ range B, (1 - p_max) ^ k := by
    have : (B : α) * p_max ≤ (C * ∑ k ∈ range B, (1 - p_max) ^ k) * p_max := by linarith
    exact le_of_mul_le_mul_right this hpmax_pos
  have hsum : ∑ k ∈ range B, (1 - p_max) ^ k ≤ ∑ k ∈ range B, (1 - p) ^ k := by
    apply sum_le_sum
    intro k _
    exact pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith) k
  have h1 : (B : α) ≤ C * ∑ k ∈ range B, (1 - p) ^ k :=
    hB_le.trans (mul_le_mul_of_nonneg_left hsum hC0)
  have h2 := mul_le_mul_of_nonneg_right h1 hp_pos.le
  linarith

/-- Monotonicity of the division-free epoch-ratio inequality in epoch width `b ≤ B`
    (without assuming `0 ≤ C`). -/
theorem epoch_ratio_mono_size {b B : ℕ} (hbB : b ≤ B) {p C : α}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbound : (B : α) * p ≤ C * (1 - (1 - p) ^ B)) :
    (b : α) * p ≤ C * (1 - (1 - p) ^ b) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · simp
  have hB_pos : 0 < B := lt_of_lt_of_le hb_pos hbB
  have hden_pos : 0 < 1 - (1 - p) ^ B := one_sub_pow_pos hB_pos hp_pos hp1
  have hBp_pos : 0 < (B : α) * p := mul_pos (Nat.cast_pos.mpr hB_pos) hp_pos
  have hC0 : 0 ≤ C := by
    by_contra hC
    push Not at hC
    have : C * (1 - (1 - p) ^ B) < 0 := mul_neg_of_neg_of_pos hC hden_pos
    linarith
  rw [one_sub_pow_eq_mul_geomSum] at hbound ⊢
  have hB_le : (B : α) ≤ C * ∑ k ∈ range B, (1 - p) ^ k := by
    have : (B : α) * p ≤ (C * ∑ k ∈ range B, (1 - p) ^ k) * p := by linarith
    exact le_of_mul_le_mul_right this hp_pos
  have hsplit : ∑ k ∈ range B, (1 - p) ^ k
      = (∑ k ∈ range b, (1 - p) ^ k) + ∑ k ∈ Ico b B, (1 - p) ^ k := by
    rw [← sum_range_add_sum_Ico _ hbB]
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq1 : 1 - p ≤ 1 := by linarith
  have htail : ∑ k ∈ Ico b B, (1 - p) ^ k ≤ ((B - b : ℕ) : α) * (1 - p) ^ b := by
    calc ∑ k ∈ Ico b B, (1 - p) ^ k
        ≤ ∑ _k ∈ Ico b B, (1 - p) ^ b :=
          sum_le_sum fun k hk => pow_le_pow_of_le_one hq0 hq1 (mem_Ico.mp hk).1
      _ = ((B - b : ℕ) : α) * (1 - p) ^ b := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hhead : (b : α) * (1 - p) ^ b ≤ ∑ k ∈ range b, (1 - p) ^ k := by
    calc (b : α) * (1 - p) ^ b
        = ∑ _k ∈ range b, (1 - p) ^ b := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range b, (1 - p) ^ k :=
          sum_le_sum fun k hk => pow_le_pow_of_le_one hq0 hq1 (mem_range.mp hk).le
  have hcast : ((B - b : ℕ) : α) = (B : α) - (b : α) := Nat.cast_sub hbB
  have hcross : (b : α) * ∑ k ∈ range B, (1 - p) ^ k
      ≤ (B : α) * ∑ k ∈ range b, (1 - p) ^ k := by
    rw [hsplit]
    have h1 : (b : α) * ∑ k ∈ Ico b B, (1 - p) ^ k ≤ ((B - b : ℕ) : α) * ((b : α) * (1 - p) ^ b) := by
      have := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg b)
      linarith
    have h2 : ((B - b : ℕ) : α) * ((b : α) * (1 - p) ^ b)
        ≤ ((B - b : ℕ) : α) * ∑ k ∈ range b, (1 - p) ^ k :=
      mul_le_mul_of_nonneg_left hhead (Nat.cast_nonneg _)
    have h3 : (b : α) * ∑ k ∈ Ico b B, (1 - p) ^ k
        ≤ ((B : α) - (b : α)) * ∑ k ∈ range b, (1 - p) ^ k := by
      rw [← hcast]; exact h1.trans h2
    linarith
  have hBb : (B : α) * (b : α) ≤ (B : α) * (C * ∑ k ∈ range b, (1 - p) ^ k) := by
    have h1 := mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg b)
    have h2 := mul_le_mul_of_nonneg_left hcross hC0
    linarith
  have hb_le : (b : α) ≤ C * ∑ k ∈ range b, (1 - p) ^ k :=
    le_of_mul_le_mul_left hBb (Nat.cast_pos.mpr hB_pos)
  have hfinal := mul_le_mul_of_nonneg_right hb_le hp_pos.le
  linarith

end GenericOrderedField

section ENNRealTransfer

/-- Helper: convert `1 - (1 - p)^B` in `ℝ≥0∞` to `ENNReal.ofReal` for `p ≤ 1`. -/
theorem ennreal_one_sub_one_sub_pow_eq (B : ℕ) {p : ℝ≥0∞} (hp1 : p ≤ 1) :
    1 - (1 - p) ^ B = ENNReal.ofReal (1 - (1 - p.toReal) ^ B) := by
  have hp_ne : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hpR0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hpR1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp1
  have hq0 : 0 ≤ 1 - p.toReal := sub_nonneg.mpr hpR1
  have hqpow1 : (1 - p.toReal) ^ B ≤ 1 := pow_le_one₀ hq0 (by linarith)
  have h1p : 1 - p = ENNReal.ofReal (1 - p.toReal) := by
    rw [ENNReal.ofReal_sub _ hpR0, ENNReal.ofReal_one, ENNReal.ofReal_toReal hp_ne]
  have hpow : (1 - p) ^ B = ENNReal.ofReal ((1 - p.toReal) ^ B) := by
    rw [h1p, ← ENNReal.ofReal_pow hq0]
  rw [hpow, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg hq0 B)]

/-- `ℝ≥0∞` monotonicity of `ratioOKENN` in epoch width `b ≤ B` for `p ≤ 1`. -/
theorem ratioOKENN_mono_width {b B : ℕ} (hbB : b ≤ B) {p C : ℝ≥0∞}
    (hp1 : p ≤ 1) (hbound : ratioOKENN B p C) : ratioOKENN b p C := by
  unfold ratioOKENN at hbound ⊢
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · simp
  by_cases hCtop : C = ⊤
  · subst hCtop
    have hpos : 0 < 1 - (1 - p) ^ b := by
      have hp_ne : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
      have hpR0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne
      have hpR1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp1
      rw [ennreal_one_sub_one_sub_pow_eq b hp1]
      exact ENNReal.ofReal_pos.mpr (one_sub_pow_pos hb_pos hpR0 hpR1)
    rw [ENNReal.top_mul hpos.ne']
    exact le_top
  · have hp_ne : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
    have hpR0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
    have hpR1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp1
    have hC0 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
    have hboundR : (B : ℝ) * p.toReal ≤ C.toReal * (1 - (1 - p.toReal) ^ B) := by
      have h1 : (B : ℝ≥0∞) * p = ENNReal.ofReal ((B : ℝ) * p.toReal) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg B), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal hp_ne]
      have h2 : C * (1 - (1 - p) ^ B) = ENNReal.ofReal (C.toReal * (1 - (1 - p.toReal) ^ B)) := by
        rw [ennreal_one_sub_one_sub_pow_eq B hp1, ENNReal.ofReal_mul hC0,
          ENNReal.ofReal_toReal hCtop]
      rw [h1, h2] at hbound
      have hden0 : 0 ≤ 1 - (1 - p.toReal) ^ B :=
        sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hpR1) (by linarith))
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 hden0)).mp hbound
    have hresR := epoch_ratio_mono_size hbB hpR0 hpR1 hboundR
    have h1 : (b : ℝ≥0∞) * p = ENNReal.ofReal ((b : ℝ) * p.toReal) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg b), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal hp_ne]
    have h2 : C * (1 - (1 - p) ^ b) = ENNReal.ofReal (C.toReal * (1 - (1 - p.toReal) ^ b)) := by
      rw [ennreal_one_sub_one_sub_pow_eq b hp1, ENNReal.ofReal_mul hC0,
        ENNReal.ofReal_toReal hCtop]
    rw [h1, h2]
    exact ENNReal.ofReal_le_ofReal hresR

/-- `ℝ≥0∞` monotonicity of `ratioOKENN` in `p₁ ≤ p₂ ≤ 1`. -/
theorem ratioOKENN_mono_p {B : ℕ} {p₁ p₂ C : ℝ≥0∞}
    (hple : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) (hbound : ratioOKENN B p₂ C) : ratioOKENN B p₁ C := by
  unfold ratioOKENN at hbound ⊢
  rcases eq_or_ne p₁ 0 with rfl | hp10
  · simp
  rcases Nat.eq_zero_or_pos B with rfl | hB_pos
  · simp
  have hp1_le1 : p₁ ≤ 1 := hple.trans hp₂
  by_cases hCtop : C = ⊤
  · subst hCtop
    have hp1_ne : p₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1_le1
    have hpos : 0 < 1 - (1 - p₁) ^ B := by
      rw [ennreal_one_sub_one_sub_pow_eq B hp1_le1]
      exact ENNReal.ofReal_pos.mpr (one_sub_pow_pos hB_pos (ENNReal.toReal_pos hp10 hp1_ne)
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp1_le1))
    rw [ENNReal.top_mul hpos.ne']
    exact le_top
  · have hp1_ne : p₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1_le1
    have hp2_ne : p₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp₂
    have hp1R0 : 0 ≤ p₁.toReal := ENNReal.toReal_nonneg
    have hpleR : p₁.toReal ≤ p₂.toReal := ENNReal.toReal_mono hp2_ne hple
    have hp2R1 : p₂.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp₂
    have hC0 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
    have hboundR : (B : ℝ) * p₂.toReal ≤ C.toReal * (1 - (1 - p₂.toReal) ^ B) := by
      have h1 : (B : ℝ≥0∞) * p₂ = ENNReal.ofReal ((B : ℝ) * p₂.toReal) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg B), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal hp2_ne]
      have h2 : C * (1 - (1 - p₂) ^ B) = ENNReal.ofReal (C.toReal * (1 - (1 - p₂.toReal) ^ B)) := by
        rw [ennreal_one_sub_one_sub_pow_eq B hp₂, ENNReal.ofReal_mul hC0,
          ENNReal.ofReal_toReal hCtop]
      rw [h1, h2] at hbound
      have hden0 : 0 ≤ 1 - (1 - p₂.toReal) ^ B :=
        sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp2R1) (by linarith))
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 hden0)).mp hbound
    have hresR := epoch_ratio_mono hp1R0 hpleR hp2R1 hboundR
    have h1 : (B : ℝ≥0∞) * p₁ = ENNReal.ofReal ((B : ℝ) * p₁.toReal) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg B), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal hp1_ne]
    have h2 : C * (1 - (1 - p₁) ^ B) = ENNReal.ofReal (C.toReal * (1 - (1 - p₁.toReal) ^ B)) := by
      rw [ennreal_one_sub_one_sub_pow_eq B hp1_le1, ENNReal.ofReal_mul hC0,
        ENNReal.ofReal_toReal hCtop]
    rw [h1, h2]
    exact ENNReal.ofReal_le_ofReal hresR

/-- Universal `ℝ≥0∞` Bernoulli bound for `ratioOKENN`. -/
theorem ratioOKENN_bernoulli_of_le (B : ℕ) {p pMax : ℝ≥0∞}
    (hple : p ≤ pMax) (hpMax : pMax ≤ 1) :
    ratioOKENN B p (1 + (B : ℝ≥0∞) * pMax) := by
  unfold ratioOKENN
  have hp1 : p ≤ 1 := hple.trans hpMax
  have hp_ne : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hpMax_ne : pMax ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hpMax
  have hpR0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hpleR : p.toReal ≤ pMax.toReal := ENNReal.toReal_mono hpMax_ne hple
  have hpMaxR1 : pMax.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hpMax
  have hresR := bernoulli_epoch_ratio_of_le B hpR0 hpleR hpMaxR1
  have h1 : (B : ℝ≥0∞) * p = ENNReal.ofReal ((B : ℝ) * p.toReal) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg B), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal hp_ne]
  have hC : 1 + (B : ℝ≥0∞) * pMax = ENNReal.ofReal (1 + (B : ℝ) * pMax.toReal) := by
    rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (Nat.cast_nonneg B) ENNReal.toReal_nonneg),
      ENNReal.ofReal_one, ENNReal.ofReal_mul (Nat.cast_nonneg B), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal hpMax_ne]
  have h2 : (1 + (B : ℝ≥0∞) * pMax) * (1 - (1 - p) ^ B) =
      ENNReal.ofReal ((1 + (B : ℝ) * pMax.toReal) * (1 - (1 - p.toReal) ^ B)) := by
    rw [hC, ennreal_one_sub_one_sub_pow_eq B hp1,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal hresR

end ENNRealTransfer

section FrozenTheorems

variable {X V K P N S_sig W G : Type} {t : Nat}

/-- **Workstream W2**: Monotonic transfer of division-free `ratioOK` to smaller `p₁ ≤ p₂`. -/
theorem ratioOK_mono_p (B : Nat) (p₁ p₂ C : ℚ) : RatioOKMonoPStmt B p₁ p₂ C :=
  fun hp₁ hle hp₂ hbound => epoch_ratio_mono hp₁ hle hp₂ hbound

/-- **Workstream W2**: Monotonic transfer of division-free `ratioOK` to smaller width `b ≤ B`. -/
theorem ratioOK_mono_width (b B : Nat) (p C : ℚ) : RatioOKMonoWidthStmt b B p C :=
  fun hbB hp0 hp1 hbound => epoch_ratio_mono_size hbB hp0 hp1 hbound

/-- **Workstream W2**: `ℝ≥0∞` monotonic transfer of `EpochRatioBound` to smaller width `b ≤ B`. -/
theorem epochRatioBound_mono_width [SampleableType W]
    (c : Construction X V K P N S_sig t W G) (b B : Nat) (C : ℝ≥0∞) :
    EpochRatioBoundMonoWidthStmt c b B C := by
  intro hbB hB H k hk
  exact ratioOKENN_mono_width hbB (prEvent_le_one _) (hB H k hk)

/-- **Workstream W2**: Universal Bernoulli bound for `EpochRatioBound`. -/
theorem epochRatioBound_of_le [SampleableType W]
    (c : Construction X V K P N S_sig t W G) (B : Nat) (pMax : ℝ≥0∞) :
    EpochRatioBoundOfLeStmt c B pMax := by
  intro hpMax hle H k hk
  exact ratioOKENN_bernoulli_of_le B (hle H k hk) hpMax

end FrozenTheorems

end Introspection.Script.TwoLevel
