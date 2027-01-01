/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Workstream W4 of the `two-level` signing-search proof: kernel-checked rational certificates for
the per-challenge upper bound `p_max` and the epoch likelihood-ratio constant

    C_K(B, p) = B · p / (1 - (1 - p)^B)

and its division-free form `B · p ≤ C · (1 - (1 - p)^B)` (which holds automatically at `p = 0`),
together with the universal crude Bernoulli bound `C_K(B, p) ≤ 1 + B · p_max`.

All numerical certificates are pure integer inequalities checked by the Lean kernel
(`decide +kernel`, zero `native_decide`), avoiding `2^32`-th power expansion via the binomial
truncation inequality

    (∑_{j=0}^{r} C(q, j) · p^j)^m · (1 - p)^(m · q) ≤ 1    (0 ≤ p ≤ 1, r ≤ q, B = m · q).

### Certified Summary (raw upper bounds before empirical arrangement/pool filters)

| Lock & level       | B      | Certified `p_max` (raw)                 | Tight `C_K` bound (bits)        | Crude `1 + B·p_max` (bits) |
|--------------------|--------|-----------------------------------------|----------------------------------|----------------------------|
| `pins-80` (80b)    | `2^32` | `< 1216687 / (10^6 · 2^32) < 2^-31.717` | `< 1.729`  (`< 0.790` bits; exact `0.7897`) | `< 2.217`  (`< 1.149` bits) |
| `pins-80` (80b)    | `2^28` | `< 1216687 / (10^6 · 2^32) < 2^-31.717` | `< 1.03851` (`< 0.055` bits; exact `0.0545`) | `< 1.077`  (`< 0.108` bits) |
| `mpins-80-dev`     | `2^32` | `< 3870835 / (10^5 · 2^32) < 2^-26.725` | `< 38.71`  (`< 5.275` bits; exact `5.2746`) | `< 39.71`  (`< 5.312` bits) |
| `tags-80` (80b)    | `2^32` | `< 710418 / (10^4 · 2^32)  < 2^-25.849` | `< 71.05`  (`< 6.151` bits; exact `6.1506`) | `< 72.05`  (`< 6.171` bits) |
| `tags-80` (80b)    | `2^30` | `< 710418 / (10^4 · 2^32)  < 2^-25.849` | `< 17.761` (`< 4.151` bits; exact `4.1506`) | `< 18.761` (`< 4.230` bits) |
| `tags-80` (80b)    | `2^28` | `< 710418 / (10^4 · 2^32)  < 2^-25.849` | `< 4.494` (`< 4.5`, `< 2.169` bits; exact `2.1677`) | `< 5.441` (`< 2.444` bits) |
| `tags-88` (88b)    | `2^32` | `< 277508 / (10^6 · 2^32)  < 2^-33.849` | `< 1.146`  (`< 0.197` bits; exact `0.1956`) | `< 1.278`  (`< 0.354` bits) |
| `tags-80-v2` (80b) | `2^28` | `< 1509408 / (10^4 · 2^32) < 2^-24.762` | `< 9.4346` (`< 3.238` bits; exact `3.2380`) | `< 10.434` (`< 3.384` bits) |
| `tags-80-v2` (80b) | `2^24` | `< 1509408 / (10^4 · 2^32) < 2^-24.762` | `< 1.324`  (`< 0.405` bits; exact `0.4045`) | `< 1.590`  (`< 0.670` bits) |
| `tags-88-v2` (88b) | `2^28` | `< 589613 / (10^6 · 2^32)  < 2^-32.762` | `< 1.01854` (`< 0.027` bits; exact `0.0265`) | `< 1.0369` (`< 0.053` bits) |
| `tags-87` (87b)    | `2^28` | `< 3579517 / (10^6 · 2^32) < 2^-30.160` | `< 1.117`  (`< 0.160` bits; exact `0.1584`) | `< 1.224`  (`< 0.292` bits) |
| `tags-87` (87b)    | `2^24` | `< 3579517 / (10^6 · 2^32) < 2^-30.160` | `< 1.0071` (`< 0.011` bits; exact `0.0101`) | `< 1.014`  (`< 0.021` bits) |
| `tags-87-h256`     | `2^28` | `< 3579517 / (10^6 · 2^32) < 2^-30.160` | `< 1.117`  (`< 0.160` bits; exact `0.1584`) | `< 1.224`  (`< 0.292` bits) |
| `tags-87-h256`     | `2^24` | `< 3579517 / (10^6 · 2^32) < 2^-30.160` | `< 1.0071` (`< 0.011` bits; exact `0.0101`) | `< 1.014`  (`< 0.021` bits) |
| `tags-79-h256-turbo` | `2^20` | `< 9163564 / (10^4 · 2^32) < 2^-22.160` | `< 1.117` (`< 0.160` bits; exact `0.1584`) | `< 1.224` (`< 0.292` bits) |
| `tags-79-h256-turbo` | `2^22` | `< 9163564 / (10^4 · 2^32) < 2^-22.160` | `< 1.514` (`< 0.599` bits; exact `0.5977`) | `< 1.895` (`< 0.923` bits) |
-/
module

public import PQSB.PinsParams
public import PQSB.MultiPins
public import PQSB.MultiPins113
public import PQSB.DualBank114
public import PQSB.MultiPins84
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

set_option exponentiation.threshold 600

namespace PQSB

open Finset

/-! ### Generic epoch likelihood-ratio theory and Bernoulli bounds -/

section Generic

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- The epoch likelihood-ratio constant `C_K(B, p) = B · p / (1 - (1 - p)^B)`. -/
def epochRatio (B : ℕ) (p : α) : α :=
  (B : α) * p / (1 - (1 - p) ^ B)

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

/-- Equivalence between `epochRatio B p ≤ C` and the division-free form
`B · p ≤ C · (1 - (1 - p)^B)` when `B > 0` and `0 < p ≤ 1`. -/
theorem epochRatio_le_iff {B : ℕ} (hB : 0 < B) {p C : α} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    epochRatio B p ≤ C ↔ (B : α) * p ≤ C * (1 - (1 - p) ^ B) :=
  div_le_iff₀ (one_sub_pow_pos hB hp0 hp1)

/-- Strict version of `epochRatio_le_iff`. -/
theorem epochRatio_lt_iff {B : ℕ} (hB : 0 < B) {p C : α} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    epochRatio B p < C ↔ (B : α) * p < C * (1 - (1 - p) ^ B) :=
  div_lt_iff₀ (one_sub_pow_pos hB hp0 hp1)

/-- Elementary lower bound `B · p < C_K(B, p)` for `B > 0` and `0 < p < 1`. -/
theorem mul_lt_epochRatio {B : ℕ} (hB : 0 < B) {p : α} (hp0 : 0 < p) (hp1 : p < 1) :
    (B : α) * p < epochRatio B p := by
  have hden_pos : 0 < 1 - (1 - p) ^ B := one_sub_pow_pos hB hp0 hp1.le
  have hpow_pos : 0 < (1 - p) ^ B := pow_pos (sub_pos.mpr hp1) B
  have hden_lt : 1 - (1 - p) ^ B < 1 := by linarith
  have hBp_pos : 0 < (B : α) * p := mul_pos (Nat.cast_pos.mpr hB) hp0
  rw [epochRatio, lt_div_iff₀ hden_pos]
  exact mul_lt_of_lt_one_right hBp_pos hden_lt

/-- **Bernoulli product bound:** `(1 + B · p) · (1 - p)^B ≤ 1` for all `0 ≤ p ≤ 1`. -/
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

/-- **Generic Bernoulli epoch-ratio bound:** `B · p ≤ (1 + B · p) · (1 - (1 - p)^B)` for all
`0 ≤ p ≤ 1` (including `p = 0`). -/
theorem bernoulli_epoch_ratio_le (B : ℕ) {p : α} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (B : α) * p ≤ (1 + (B : α) * p) * (1 - (1 - p) ^ B) := by
  have h := one_add_mul_mul_one_sub_pow_le_one B hp0 hp1
  linarith

/-- **Crude Bernoulli bound from `p ≤ p_max`:** `B · p ≤ (1 + B · p_max) · (1 - (1 - p)^B)`
whenever `0 ≤ p ≤ p_max ≤ 1`. -/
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

/-- Crude Bernoulli bound from `p ≤ p_max` and `1 + B · p_max ≤ C`:
`B · p ≤ C · (1 - (1 - p)^B)` whenever `0 ≤ p ≤ p_max ≤ 1`. -/
theorem bernoulli_epoch_ratio_of_le_const (B : ℕ) {p p_max C : α}
    (hp0 : 0 ≤ p) (hple : p ≤ p_max) (hp1 : p_max ≤ 1)
    (hC : 1 + (B : α) * p_max ≤ C) :
    (B : α) * p ≤ C * (1 - (1 - p) ^ B) := by
  have h1 := bernoulli_epoch_ratio_of_le B hp0 hple hp1
  have hden : 0 ≤ 1 - (1 - p) ^ B :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hple.trans hp1)) (sub_le_self 1 hp0))
  exact h1.trans (mul_le_mul_of_nonneg_right hC hden)

/-- Crude Bernoulli upper bound on `epochRatio`: `C_K(B, p) ≤ 1 + B · p`. -/
theorem epochRatio_le_one_add_mul {B : ℕ} (hB : 0 < B) {p : α} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    epochRatio B p ≤ 1 + (B : α) * p :=
  (epochRatio_le_iff hB hp0 hp1).mpr (bernoulli_epoch_ratio_le B hp0.le hp1)

/-- Crude Bernoulli upper bound on `epochRatio` from `p ≤ p_max`: `C_K(B, p) ≤ 1 + B · p_max`. -/
theorem epochRatio_le_one_add_mul_of_le {B : ℕ} (hB : 0 < B) {p p_max : α}
    (hp0 : 0 < p) (hple : p ≤ p_max) (hp1 : p_max ≤ 1) :
    epochRatio B p ≤ 1 + (B : α) * p_max :=
  (epochRatio_le_iff hB hp0 (hple.trans hp1)).mpr (bernoulli_epoch_ratio_of_le B hp0.le hple hp1)

/-- **Monotonicity of the epoch-ratio inequality in `p`:** if `B · p_max ≤ C · (1 - (1 - p_max)^B)`
for `0 < p_max ≤ 1` and `C ≥ 0`, then `B · p ≤ C · (1 - (1 - p)^B)` for every `0 ≤ p ≤ p_max`
(including `p = 0`). -/
theorem epoch_ratio_mono {B : ℕ} {p p_max C : α}
    (hp0 : 0 ≤ p) (hple : p ≤ p_max) (hp1 : p_max ≤ 1) (hp_pos : 0 < p_max)
    (hC0 : 0 ≤ C) (hbound : (B : α) * p_max ≤ C * (1 - (1 - p_max) ^ B)) :
    (B : α) * p ≤ C * (1 - (1 - p) ^ B) := by
  rw [one_sub_pow_eq_mul_geomSum] at hbound ⊢
  have hB_le : (B : α) ≤ C * ∑ k ∈ range B, (1 - p_max) ^ k := by
    have : (B : α) * p_max ≤ (C * ∑ k ∈ range B, (1 - p_max) ^ k) * p_max := by
      linarith
    exact le_of_mul_le_mul_right this hp_pos
  have hsum : ∑ k ∈ range B, (1 - p_max) ^ k ≤ ∑ k ∈ range B, (1 - p) ^ k := by
    apply sum_le_sum
    intro k _
    exact pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith) k
  have h1 : (B : α) ≤ C * ∑ k ∈ range B, (1 - p) ^ k :=
    hB_le.trans (mul_le_mul_of_nonneg_left hsum hC0)
  have h2 := mul_le_mul_of_nonneg_right h1 hp0
  linarith

/-- Monotonicity of `epochRatio B p` in `p ∈ (0, 1]`. -/
theorem epochRatio_mono {B : ℕ} (hB : 0 < B) {p p_max : α}
    (hp0 : 0 < p) (hple : p ≤ p_max) (hp1 : p_max ≤ 1) :
    epochRatio B p ≤ epochRatio B p_max := by
  have hp_pos : 0 < p_max := lt_of_lt_of_le hp0 hple
  have hC0 : 0 ≤ epochRatio B p_max :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg B) hp_pos.le) (one_sub_pow_pos hB hp_pos hp1).le
  have hbound : (B : α) * p_max ≤ epochRatio B p_max * (1 - (1 - p_max) ^ B) :=
    (epochRatio_le_iff hB hp_pos hp1).mp le_rfl
  exact (epochRatio_le_iff hB hp0 (hple.trans hp1)).mpr
    (epoch_ratio_mono hp0.le hple hp1 hp_pos hC0 hbound)

/-- **Monotonicity in the epoch size `b ≤ B` (partial last epoch):** if
`B · p ≤ C · (1 - (1 - p)^B)` for `0 ≤ p ≤ 1` and `0 ≤ C`, then the same `C` satisfies
`b · p ≤ C · (1 - (1 - p)^b)` for every `b ≤ B`. -/
theorem epoch_ratio_mono_size {b B : ℕ} (hbB : b ≤ B) {p C : α}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hC0 : 0 ≤ C)
    (hbound : (B : α) * p ≤ C * (1 - (1 - p) ^ B)) :
    (b : α) * p ≤ C * (1 - (1 - p) ^ b) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
  · simp
  have hB_pos : 0 < B := lt_of_lt_of_le hb_pos hbB
  rw [one_sub_pow_eq_mul_geomSum] at hbound ⊢
  have hB_le : (B : α) ≤ C * ∑ k ∈ range B, (1 - p) ^ k := by
    have : (B : α) * p ≤ (C * ∑ k ∈ range B, (1 - p) ^ k) * p := by linarith
    exact le_of_mul_le_mul_right this hp_pos
  -- Show `b * ∑_{k < B} (1 - p)^k ≤ B * ∑_{k < b} (1 - p)^k`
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

/-! ### Binomial-truncation certificate engine -/

/-- Truncated binomial expansion `∑_{j=0}^{r} C(q, j) · p^j` of `(1 + p)^q`. -/
def binomSum (q r : ℕ) (p : α) : α :=
  ∑ j ∈ range (r + 1), (Nat.choose q j : α) * p ^ j

/-- Kernel-friendly integer numerator `d^r · binomSum q r (a / d)`, computing `C(q, j)` via
`q.descFactorial j / j!` in `O(r)` steps rather than Pascal recursion on `q`. -/
def binomSumNum (q r a d : ℕ) : ℕ :=
  ∑ j ∈ range (r + 1), (q.descFactorial j / j.factorial) * a ^ j * d ^ (r - j)

/-- Exact correspondence between `binomSum` at `a / d` and `binomSumNum q r a d / d^r`. -/
theorem binomSum_div_eq (q r a d : ℕ) (hd : (d : α) ≠ 0) :
    binomSum q r ((a : α) / (d : α)) = (binomSumNum q r a d : α) / (d : α) ^ r := by
  unfold binomSum binomSumNum
  rw [Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro j hj
  have hjle : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Nat.choose_eq_descFactorial_div_factorial]
  push_cast
  have hsplit : (d : α) ^ r = (d : α) ^ j * (d : α) ^ (r - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjle]
  have hdj : (d : α) ^ j ≠ 0 := pow_ne_zero j hd
  have hdr : (d : α) ^ (r - j) ≠ 0 := pow_ne_zero (r - j) hd
  rw [div_pow, hsplit]
  field_simp

/-- Truncated binomial sum lower-bounds `(1 + p)^q` for `p ≥ 0` and `r ≤ q`. -/
theorem binomSum_le_one_add_pow {q r : ℕ} (hr : r ≤ q) {p : α} (hp0 : 0 ≤ p) :
    binomSum q r p ≤ (1 + p) ^ q := by
  have hpow : (1 + p) ^ q = ∑ j ∈ range (q + 1), (Nat.choose q j : α) * p ^ j := by
    rw [add_comm, add_pow]
    apply sum_congr rfl
    intro j _
    simp [mul_comm]
  rw [hpow, binomSum]
  refine sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hr)) ?_
  intro j _ _
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 j)

/-- **Key product bound:** `(binomSum q r p)^m · (1 - p)^(m · q) ≤ 1` for `0 ≤ p ≤ 1` and `r ≤ q`. -/
theorem binomSum_pow_mul_one_sub_pow_le_one {m q r : ℕ} (hr : r ≤ q) {p : α}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomSum q r p ^ m * (1 - p) ^ (m * q) ≤ 1 := by
  have hS0 : 0 ≤ binomSum q r p :=
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 j)
  have h1 : binomSum q r p * (1 - p) ^ q ≤ 1 := by
    have hle := binomSum_le_one_add_pow hr hp0
    have hnonneg : 0 ≤ (1 - p) ^ q := pow_nonneg (sub_nonneg.mpr hp1) q
    have hmul : binomSum q r p * (1 - p) ^ q ≤ (1 + p) ^ q * (1 - p) ^ q :=
      mul_le_mul_of_nonneg_right hle hnonneg
    have hprod : (1 + p) ^ q * (1 - p) ^ q = (1 - p ^ 2) ^ q := by
      rw [← mul_pow]; congr 1; ring
    have hbase0 : 0 ≤ 1 - p ^ 2 := by nlinarith
    have hbase1 : 1 - p ^ 2 ≤ 1 := by nlinarith
    have hpow : (1 - p ^ 2) ^ q ≤ 1 := pow_le_one₀ hbase0 hbase1
    linarith
  have hnonneg : 0 ≤ binomSum q r p * (1 - p) ^ q :=
    mul_nonneg hS0 (pow_nonneg (sub_nonneg.mpr hp1) q)
  calc binomSum q r p ^ m * (1 - p) ^ (m * q)
      = binomSum q r p ^ m * ((1 - p) ^ q) ^ m := by rw [mul_comm m q, pow_mul]
    _ = (binomSum q r p * (1 - p) ^ q) ^ m := by rw [← mul_pow]
    _ ≤ 1 ^ m := pow_le_pow_left₀ hnonneg h1 m
    _ = 1 := one_pow m

/-- From any positive lower bound `L ≤ (binomSum q r p)^m` and the rational check
`B · p · L < C · (L - 1)`, conclude the strict epoch-ratio inequality
`B · p < C · (1 - (1 - p)^B)`. -/
theorem epoch_ratio_of_binomSum_lt {B m q r : ℕ} (hB : B = m * q) (hr : r ≤ q)
    {p C L : α} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hC0 : 0 ≤ C) (hL0 : 0 < L)
    (hL : L ≤ binomSum q r p ^ m) (hcert : (B : α) * p * L < C * (L - 1)) :
    (B : α) * p < C * (1 - (1 - p) ^ B) := by
  subst hB
  have hprod : binomSum q r p ^ m * (1 - p) ^ (m * q) ≤ 1 :=
    binomSum_pow_mul_one_sub_pow_le_one hr hp0 hp1
  have hpow0 : 0 ≤ (1 - p) ^ (m * q) := pow_nonneg (sub_nonneg.mpr hp1) (m * q)
  have hLprod : L * (1 - p) ^ (m * q) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hL hpow0).trans hprod
  have hsub : L - 1 ≤ L * (1 - (1 - p) ^ (m * q)) := by linarith
  have hCmul : C * (L - 1) ≤ (C * (1 - (1 - p) ^ (m * q))) * L := by
    have := mul_le_mul_of_nonneg_left hsub hC0
    linarith
  exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hcert hCmul) hL0.le

/-- **Pure natural-number certificate for the strict epoch-ratio inequality at `p = a / d`:**
checking two `ℕ` inequalities (`hs` and `hcert`, both suitable for `decide +kernel`) proves
`B · (a / d) < (cNum / cDen) · (1 - (1 - a / d)^B)`. -/
theorem epoch_ratio_cert_nat {B m q r a d sNum sDen cNum cDen : ℕ}
    (hB : B = m * q) (hr : r ≤ q)
    (hd : 0 < d) (had : a ≤ d)
    (hsDen : 0 < sDen) (hsNum : 0 < sNum) (hcDen : 0 < cDen)
    (hs : sNum * d ^ r ≤ sDen * binomSumNum q r a d)
    (hcert : B * a * sNum ^ m * cDen + cNum * d * sDen ^ m < cNum * d * sNum ^ m) :
    (B : α) * ((a : α) / (d : α)) <
      ((cNum : α) / (cDen : α)) * (1 - (1 - (a : α) / (d : α)) ^ B) := by
  have hd_pos : (0 : α) < d := Nat.cast_pos.mpr hd
  have hsDen_pos : (0 : α) < sDen := Nat.cast_pos.mpr hsDen
  have hsNum_pos : (0 : α) < sNum := Nat.cast_pos.mpr hsNum
  have hcDen_pos : (0 : α) < cDen := Nat.cast_pos.mpr hcDen
  have hp0 : (0 : α) ≤ (a : α) / (d : α) := div_nonneg (Nat.cast_nonneg a) hd_pos.le
  have hp1 : (a : α) / (d : α) ≤ 1 := (div_le_one hd_pos).mpr (Nat.cast_le.mpr had)
  have hC0 : (0 : α) ≤ (cNum : α) / (cDen : α) := div_nonneg (Nat.cast_nonneg cNum) hcDen_pos.le
  have hs_le : (sNum : α) / (sDen : α) ≤ binomSum q r ((a : α) / (d : α)) := by
    rw [binomSum_div_eq q r a d hd_pos.ne']
    rw [div_le_div_iff₀ hsDen_pos (pow_pos hd_pos r), mul_comm (binomSumNum q r a d : α)]
    exact_mod_cast hs
  have hL0 : (0 : α) < ((sNum : α) / (sDen : α)) ^ m :=
    pow_pos (div_pos hsNum_pos hsDen_pos) m
  have hL : ((sNum : α) / (sDen : α)) ^ m ≤ binomSum q r ((a : α) / (d : α)) ^ m :=
    pow_le_pow_left₀ (div_nonneg hsNum_pos.le hsDen_pos.le) hs_le m
  have hcert_cast : ((B * a * sNum ^ m * cDen + cNum * d * sDen ^ m : ℕ) : α) <
      ((cNum * d * sNum ^ m : ℕ) : α) := by exact_mod_cast hcert
  have hcert_α : (B : α) * ((a : α) / (d : α)) * ((sNum : α) / (sDen : α)) ^ m <
      ((cNum : α) / (cDen : α)) * (((sNum : α) / (sDen : α)) ^ m - 1) := by
    have hsDenm_pos : (0 : α) < (sDen : α) ^ m := pow_pos hsDen_pos m
    have hdenom_pos : (0 : α) < (d : α) * (sDen : α) ^ m * (cDen : α) :=
      mul_pos (mul_pos hd_pos hsDenm_pos) hcDen_pos
    rw [div_pow]
    have hdiff : (B : α) * ((a : α) / (d : α)) * ((sNum : α) ^ m / (sDen : α) ^ m) *
          ((d : α) * (sDen : α) ^ m * (cDen : α))
        < ((cNum : α) / (cDen : α)) * ((sNum : α) ^ m / (sDen : α) ^ m - 1) *
          ((d : α) * (sDen : α) ^ m * (cDen : α)) := by
      have hL_eq : (B : α) * ((a : α) / (d : α)) * ((sNum : α) ^ m / (sDen : α) ^ m) *
            ((d : α) * (sDen : α) ^ m * (cDen : α))
          = (B : α) * (a : α) * (sNum : α) ^ m * (cDen : α) := by field_simp
      have hR_eq : ((cNum : α) / (cDen : α)) * ((sNum : α) ^ m / (sDen : α) ^ m - 1) *
            ((d : α) * (sDen : α) ^ m * (cDen : α))
          = (cNum : α) * (d : α) * (sNum : α) ^ m - (cNum : α) * (d : α) * (sDen : α) ^ m := by
        field_simp
      rw [hL_eq, hR_eq]
      push_cast at hcert_cast
      linarith
    exact lt_of_mul_lt_mul_right hdiff hdenom_pos.le
  exact epoch_ratio_of_binomSum_lt hB hr hp0 hp1 hC0 hL0 hL hcert_α

/-- Combine `epoch_ratio_cert_nat` with `epoch_ratio_mono`: for every `0 ≤ p ≤ a / d`,
`B · p ≤ (cNum / cDen) · (1 - (1 - p)^B)`. -/
theorem epoch_ratio_le_of_cert {B m q r a d sNum sDen cNum cDen : ℕ}
    (hB : B = m * q) (hr : r ≤ q)
    (ha : 0 < a) (hd : 0 < d) (had : a ≤ d)
    (hsDen : 0 < sDen) (hsNum : 0 < sNum) (hcDen : 0 < cDen)
    (hs : sNum * d ^ r ≤ sDen * binomSumNum q r a d)
    (hcert : B * a * sNum ^ m * cDen + cNum * d * sDen ^ m < cNum * d * sNum ^ m)
    {p : α} (hp0 : 0 ≤ p) (hple : p ≤ (a : α) / (d : α)) :
    (B : α) * p ≤ ((cNum : α) / (cDen : α)) * (1 - (1 - p) ^ B) := by
  have hd_pos : (0 : α) < d := Nat.cast_pos.mpr hd
  have hpmax_pos : (0 : α) < (a : α) / (d : α) := div_pos (Nat.cast_pos.mpr ha) hd_pos
  have hpmax_le1 : (a : α) / (d : α) ≤ 1 := (div_le_one hd_pos).mpr (Nat.cast_le.mpr had)
  have hC0 : (0 : α) ≤ (cNum : α) / (cDen : α) :=
    div_nonneg (Nat.cast_nonneg cNum) (Nat.cast_pos.mpr hcDen).le
  have hstrict :=
    epoch_ratio_cert_nat (α := α) hB hr hd had hsDen hsNum hcDen hs hcert
  exact epoch_ratio_mono hp0 hple hpmax_le1 hpmax_pos hC0 hstrict.le

/-- Strict bound `epochRatio B p < cNum / cDen` for any `0 < p ≤ a / d`. -/
theorem epochRatio_lt_of_cert {B m q r a d sNum sDen cNum cDen : ℕ}
    (hB : B = m * q) (hBpos : 0 < B) (hr : r ≤ q)
    (ha : 0 < a) (hd : 0 < d) (had : a ≤ d)
    (hsDen : 0 < sDen) (hsNum : 0 < sNum) (hcDen : 0 < cDen)
    (hs : sNum * d ^ r ≤ sDen * binomSumNum q r a d)
    (hcert : B * a * sNum ^ m * cDen + cNum * d * sDen ^ m < cNum * d * sNum ^ m)
    {p : α} (hp0 : 0 < p) (hple : p ≤ (a : α) / (d : α)) :
    epochRatio B p < (cNum : α) / (cDen : α) := by
  have hd_pos : (0 : α) < d := Nat.cast_pos.mpr hd
  have hpmax_pos : (0 : α) < (a : α) / (d : α) := div_pos (Nat.cast_pos.mpr ha) hd_pos
  have hpmax_le1 : (a : α) / (d : α) ≤ 1 := (div_le_one hd_pos).mpr (Nat.cast_le.mpr had)
  have hmono := epochRatio_mono hBpos hp0 hple hpmax_le1
  have hstrict : epochRatio B ((a : α) / (d : α)) < (cNum : α) / (cDen : α) :=
    (epochRatio_lt_iff hBpos hpmax_pos hpmax_le1).mpr
      (epoch_ratio_cert_nat (α := α) hB hr hd had hsDen hsNum hcDen hs hcert)
  exact lt_of_le_of_lt hmono hstrict

/-- Convert a kernel-checked integer bit bound `cNum^k < cDen^k · 2^e` into
`((cNum : α) / cDen)^k < 2^e` (i.e. `log₂(cNum / cDen) < e / k`). -/
theorem nat_ratio_pow_lt_two_pow {cNum cDen k e : ℕ} (hcDen : 0 < cDen)
    (h : cNum ^ k < cDen ^ k * 2 ^ e) :
    ((cNum : α) / (cDen : α)) ^ k < (2 : α) ^ e := by
  have hcDen' : (0 : α) < (cDen : α) ^ k := pow_pos (Nat.cast_pos.mpr hcDen) k
  rw [div_pow, div_lt_iff₀ hcDen']
  have h' : ((cNum ^ k : ℕ) : α) < ((cDen ^ k * 2 ^ e : ℕ) : α) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- Helper to convert a kernel-checked `rawNum * d < a * den` into `rawNum / den < a / d`. -/
theorem rat_div_lt_div_of_nat {rawNum den a d : ℕ} (hden : 0 < den) (hd : 0 < d)
    (h : rawNum * d < a * den) :
    (rawNum : ℚ) / (den : ℚ) < (a : ℚ) / (d : ℚ) := by
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hden) (Nat.cast_pos.mpr hd)]
  exact_mod_cast h

/-- Helper to convert a kernel-checked `a * den < rawNum * d` into `a / d < rawNum / den`. -/
theorem rat_div_lt_div_of_nat' {rawNum den a d : ℕ} (hden : 0 < den) (hd : 0 < d)
    (h : a * den < rawNum * d) :
    (a : ℚ) / (d : ℚ) < (rawNum : ℚ) / (den : ℚ) := by
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hden)]
  exact_mod_cast h

end Generic

/-! ### Exact raw per-challenge success bounds `p_raw` and compact rational upper bounds `p_max`

For each SegWit lock, `p_raw` is the exact rational raw per-challenge probability before the
signer's empirical arrangement/pool filter (`p_K ≤ p_raw`):
- `pins-80`: `pinThetaNum 79 4 segwitD80 / secpQ^9 ≈ 2^(-31.717042)`
- `mpins-80-dev`: `pptRawThetaNum pptD80 / secpQ^8 ≈ 2^(-26.725427)`
- `tags-80`: `tag113RawThetaNum pptD80 / secpQ^8 ≈ 2^(-25.849404)`
- `tags-88`: `tag113RawThetaNum pptD88 / secpQ^8 ≈ 2^(-33.849404)`
-/

/-- Exact raw per-challenge probability for `pins-80` (`N = 79, h = 9, p = 4, D = segwitD80`). -/
def pins80RawP : ℚ := (pinThetaNum 79 4 segwitD80 : ℚ) / (secpQ : ℚ) ^ 9

/-- Compact rational upper bound on `pins80RawP`: `1216687 / (10^6 · 2^32) ≈ 2.832820 × 10⁻¹⁰`
(so `2^32 · pins80PMax = 1.216687`). -/
def pins80PMax : ℚ := (1216687 : ℚ) / ((10 ^ 6 * 2 ^ 32 : ℕ) : ℚ)

/-- Exact raw per-challenge probability for `mpins-80-dev` (`N = 105, h = 8, D = pptD80`). -/
def mpins80RawP : ℚ := (pptRawThetaNum pptD80 : ℚ) / (secpQ : ℚ) ^ 8

/-- Compact rational upper bound on `mpins80RawP`: `3870835 / (10^5 · 2^32) ≈ 9.012490 × 10⁻⁹`
(so `2^32 · mpins80PMax = 38.70835`). -/
def mpins80PMax : ℚ := (3870835 : ℚ) / ((10 ^ 5 * 2 ^ 32 : ℕ) : ℚ)

/-- Exact raw per-challenge probability for `tags-80` (`N = 113, h = 8, D = pptD80`). -/
def tags80RawP : ℚ := (tag113RawThetaNum pptD80 : ℚ) / (secpQ : ℚ) ^ 8

/-- Compact rational upper bound on `tags80RawP`: `710418 / (10^4 · 2^32) ≈ 1.654071 × 10⁻⁸`
(so `2^32 · tags80PMax = 71.0418`, `2^30 · tags80PMax = 17.76045`, `2^28 · tags80PMax = 4.4401125`). -/
def tags80PMax : ℚ := (710418 : ℚ) / ((10 ^ 4 * 2 ^ 32 : ℕ) : ℚ)

/-- Exact raw per-challenge probability for `tags-88` (`N = 113, h = 8, D = pptD88`). -/
def tags88RawP : ℚ := (tag113RawThetaNum pptD88 : ℚ) / (secpQ : ℚ) ^ 8

/-- Compact rational upper bound on `tags88RawP`: `277508 / (10^6 · 2^32) ≈ 6.461237 × 10⁻¹¹`
(so `2^32 · tags88PMax = 0.277508`). -/
def tags88PMax : ℚ := (277508 : ℚ) / ((10 ^ 6 * 2 ^ 32 : ℕ) : ℚ)

theorem pins80RawP_pos : 0 < pins80RawP := by
  unfold pins80RawP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 9)

theorem mpins80RawP_pos : 0 < mpins80RawP := by
  unfold mpins80RawP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 8)

theorem tags80RawP_pos : 0 < tags80RawP := by
  unfold tags80RawP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 8)

theorem tags88RawP_pos : 0 < tags88RawP := by
  unfold tags88RawP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 8)

/-- Kernel-checked rational upper bound `pins80RawP < pins80PMax`. -/
theorem pins80RawP_lt_pMax : pins80RawP < pins80PMax := by
  unfold pins80RawP pins80PMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 9) (by decide +kernel) (by decide +kernel)

/-- Power-of-two upper bound `pins80RawP < 2^(-31.717)` from `PinsParams.segwit_nonce_other`. -/
theorem pins80RawP_lt_pow2 : pins80RawP ^ 1000 * 2 ^ 31717 < 1 := by
  unfold pins80RawP
  rw [← Nat.cast_pow]
  exact ratio_pow_lt_one (pow_pos secpQ_pos 9) segwit_nonce_other.2.2.1.1

/-- Kernel-checked rational upper bound `mpins80RawP < mpins80PMax`. -/
theorem mpins80RawP_lt_pMax : mpins80RawP < mpins80PMax := by
  unfold mpins80RawP mpins80PMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 8) (by decide +kernel) (by decide +kernel)

/-- Power-of-two upper bound `mpins80RawP < 2^(-26.725)` from `MultiPins.ppt_raw_nonce_counts`. -/
theorem mpins80RawP_lt_pow2 : mpins80RawP ^ 1000 * 2 ^ 26725 < 1 := by
  unfold mpins80RawP
  rw [← Nat.cast_pow]
  exact ratio_pow_lt_one (pow_pos secpQ_pos 8) ppt_raw_nonce_counts.1.1

/-- Kernel-checked rational upper bound `tags80RawP < tags80PMax`. -/
theorem tags80RawP_lt_pMax : tags80RawP < tags80PMax := by
  unfold tags80RawP tags80PMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 8) (by decide +kernel) (by decide +kernel)

/-- Power-of-two upper bound `tags80RawP < 2^(-25.849)` from `MultiPins113.tag113_raw_nonce_counts`. -/
theorem tags80RawP_lt_pow2 : tags80RawP ^ 1000 * 2 ^ 25849 < 1 := by
  unfold tags80RawP
  rw [← Nat.cast_pow]
  exact ratio_pow_lt_one (pow_pos secpQ_pos 8) tag113_raw_nonce_counts.2.2.1.1

/-- Kernel-checked rational upper bound `tags88RawP < tags88PMax`. -/
theorem tags88RawP_lt_pMax : tags88RawP < tags88PMax := by
  unfold tags88RawP tags88PMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 8) (by decide +kernel) (by decide +kernel)

/-- Power-of-two upper bound `tags88RawP < 2^(-33.849)` from `MultiPins113.tag113_raw_nonce_counts`. -/
theorem tags88RawP_lt_pow2 : tags88RawP ^ 1000 * 2 ^ 33849 < 1 := by
  unfold tags88RawP
  rw [← Nat.cast_pow]
  exact ratio_pow_lt_one (pow_pos secpQ_pos 8) tag113_raw_nonce_counts.2.2.2.1.1

/-! ### Kernel-checked integer certificates for the six `(lock, B)` points -/

private theorem pins80_B32_s_cert :
    33758 * (10 ^ 6 * 2 ^ 32) ^ 7 ≤ 10000 * binomSumNum (2 ^ 32) 7 1216687 (10 ^ 6 * 2 ^ 32) := by
  decide +kernel

private theorem pins80_B32_c_cert :
    2 ^ 32 * 1216687 * 33758 ^ 1 * 1000 + 1729 * (10 ^ 6 * 2 ^ 32) * 10000 ^ 1
      < 1729 * (10 ^ 6 * 2 ^ 32) * 33758 ^ 1 := by
  decide +kernel

private theorem pins80_B28_s_cert :
    10790088 * (10 ^ 6 * 2 ^ 32) ^ 4 ≤ 10 ^ 7 * binomSumNum (2 ^ 28) 4 1216687 (10 ^ 6 * 2 ^ 32) := by
  decide +kernel

private theorem pins80_B28_c_cert :
    2 ^ 28 * 1216687 * 10790088 ^ 1 * 100000 + 103851 * (10 ^ 6 * 2 ^ 32) * (10 ^ 7) ^ 1
      < 103851 * (10 ^ 6 * 2 ^ 32) * 10790088 ^ 1 := by
  decide +kernel

private theorem mpins80_B32_s_cert :
    3419 * (10 ^ 5 * 2 ^ 32) ^ 1 ≤ 1000 * binomSumNum (2 ^ 28) 1 3870835 (10 ^ 5 * 2 ^ 32) := by
  decide +kernel

private theorem mpins80_B32_c_cert :
    2 ^ 32 * 3870835 * 3419 ^ 16 * 100 + 3871 * (10 ^ 5 * 2 ^ 32) * 1000 ^ 16
      < 3871 * (10 ^ 5 * 2 ^ 32) * 3419 ^ 16 := by
  decide +kernel

private theorem tags80_B32_s_cert :
    544 * (10 ^ 4 * 2 ^ 32) ^ 1 ≤ 100 * binomSumNum (2 ^ 28) 1 710418 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags80_B32_c_cert :
    2 ^ 32 * 710418 * 544 ^ 16 * 100 + 7105 * (10 ^ 4 * 2 ^ 32) * 100 ^ 16
      < 7105 * (10 ^ 4 * 2 ^ 32) * 544 ^ 16 := by
  decide +kernel

private theorem tags80_B30_s_cert :
    272 * (10 ^ 4 * 2 ^ 32) ^ 2 ≤ 100 * binomSumNum (2 ^ 26) 2 710418 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags80_B30_c_cert :
    2 ^ 30 * 710418 * 272 ^ 16 * 1000 + 17761 * (10 ^ 4 * 2 ^ 32) * 100 ^ 16
      < 17761 * (10 ^ 4 * 2 ^ 32) * 272 ^ 16 := by
  decide +kernel

private theorem tags80_B28_s_cert :
    3031 * (10 ^ 4 * 2 ^ 32) ^ 5 ≤ 1000 * binomSumNum (2 ^ 26) 5 710418 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags80_B28_c_cert :
    2 ^ 28 * 710418 * 3031 ^ 4 * 1000 + 4494 * (10 ^ 4 * 2 ^ 32) * 1000 ^ 4
      < 4494 * (10 ^ 4 * 2 ^ 32) * 3031 ^ 4 := by
  decide +kernel

private theorem tags88_B32_s_cert :
    13198 * (10 ^ 6 * 2 ^ 32) ^ 4 ≤ 10000 * binomSumNum (2 ^ 32) 4 277508 (10 ^ 6 * 2 ^ 32) := by
  decide +kernel

private theorem tags88_B32_c_cert :
    2 ^ 32 * 277508 * 13198 ^ 1 * 1000 + 1146 * (10 ^ 6 * 2 ^ 32) * 10000 ^ 1
      < 1146 * (10 ^ 6 * 2 ^ 32) * 13198 ^ 1 := by
  decide +kernel

/-! ### 1. `pins-80` at `B = 2^32`

Exact raw `p_raw ≈ 2.832820 × 10⁻¹⁰ = 2^(-31.717042)`, `B · p_raw ≈ 1.216687`.
- Tight epoch constant: `C_K ≈ 1.728764 < 1.729` (`log₂ C_K ≈ 0.7897 < 0.790` bits).
- Crude Bernoulli bound: `1 + B · p_max = 2.216687 < 2.217` (`log₂ ≈ 1.1484 < 1.149` bits).
-/

/-- **Tight `C_K` certificate for `pins-80` at `B = 2^32`:** `C_K < 1.729` (`< 0.790` bits). -/
theorem pins80_twoLevel_C_lt : epochRatio (2 ^ 32) pins80RawP < 1729 / 1000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 32) (r := 7) (sNum := 33758) (sDen := 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pins80_B32_s_cert pins80_B32_c_cert pins80RawP_pos pins80RawP_lt_pMax.le

/-- **Division-free epoch ratio bound for `pins-80` at `B = 2^32`:** holds for every
`0 ≤ p ≤ pins80PMax` (in particular for `p = 0` and any `p_K ≤ pins80RawP`). -/
theorem pins80_twoLevel_ratio_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ pins80PMax) :
    ((2 ^ 32 : ℕ) : ℚ) * p ≤ (1729 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 32)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 32) (r := 7) (sNum := 33758) (sDen := 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    pins80_B32_s_cert pins80_B32_c_cert hp0 hple

/-- **Crude Bernoulli bound for `pins-80` at `B = 2^32`:** `1 + B · p_max < 2.217` (`< 1.149` bits). -/
theorem pins80_twoLevel_bernoulli_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ pins80PMax) :
    ((2 ^ 32 : ℕ) : ℚ) * p ≤ (2217 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 32)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 32) hp0 hple
    (by unfold pins80PMax; norm_num) (by unfold pins80PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `pins-80` at `B = 2^32`:
`log₂(1.729) < 0.790` bits (tight) and `log₂(2.217) < 1.149` bits (crude Bernoulli). -/
theorem pins80_twoLevel_C_bits :
    ((1729 : ℚ) / 1000) ^ 1000 < 2 ^ 790
    ∧ ((2217 : ℚ) / 1000) ^ 1000 < 2 ^ 1149 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-- **Tight `C_K` certificate for `pins-80` at `B = 2^28`:** `C_K < 1.03851` (`< 0.055` bits). -/
theorem pins80_twoLevel_C_B28_lt : epochRatio (2 ^ 28) pins80RawP < 103851 / 100000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 28) (r := 4) (sNum := 10790088) (sDen := 10 ^ 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pins80_B28_s_cert pins80_B28_c_cert pins80RawP_pos pins80RawP_lt_pMax.le

/-- **Division-free epoch ratio bound for `pins-80` at `B = 2^28`:** holds for every
`0 ≤ p ≤ pins80PMax` (in particular for `p = 0` and any `p_K ≤ pins80RawP`). -/
theorem pins80_twoLevel_ratio_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ pins80PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (103851 / 100000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 28) (r := 4) (sNum := 10790088) (sDen := 10 ^ 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    pins80_B28_s_cert pins80_B28_c_cert hp0 hple

/-- **Crude Bernoulli bound for `pins-80` at `B = 2^28`:** `1 + B · p_max < 1.077`
(`< 0.108` bits). -/
theorem pins80_twoLevel_bernoulli_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ pins80PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (1077 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 28) hp0 hple
    (by unfold pins80PMax; norm_num) (by unfold pins80PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `pins-80` at `B = 2^28`:
`log₂(1.03851) < 0.055` bits (tight) and `log₂(1.077) < 0.108` bits (crude Bernoulli). -/
theorem pins80_twoLevel_C_B28_bits :
    ((103851 : ℚ) / 100000) ^ 1000 < 2 ^ 55
    ∧ ((1077 : ℚ) / 1000) ^ 1000 < 2 ^ 108 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-! ### 2. `mpins-80-dev` at `B = 2^32`

Exact raw `p_raw ≈ 9.012489 × 10⁻⁹ = 2^(-26.725427)`, `B · p_raw ≈ 38.708345`.
- Tight epoch constant: `38.70 < C_K ≈ 38.708345 < 38.71 < 38.73` (`log₂ C_K ≈ 5.2746 < 5.275` bits).
- Crude Bernoulli bound: `1 + B · p_max = 39.70835 < 39.71` (`log₂ ≈ 5.3114 < 5.312` bits).
-/

/-- **Tight `C_K` certificate for `mpins-80-dev` at `B = 2^32`:** `C_K < 38.71` (`< 5.275` bits). -/
theorem mpins80_twoLevel_C_lt_tight : epochRatio (2 ^ 32) mpins80RawP < 3871 / 100 :=
  epochRatio_lt_of_cert (m := 16) (q := 2 ^ 28) (r := 1) (sNum := 3419) (sDen := 1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) mpins80_B32_s_cert mpins80_B32_c_cert mpins80RawP_pos mpins80RawP_lt_pMax.le

/-- Plan-W4 headline bound for `mpins-80-dev` at `B = 2^32`: `C_K < 38.73`. -/
theorem mpins80_twoLevel_C_lt : epochRatio (2 ^ 32) mpins80RawP < 3873 / 100 :=
  lt_trans mpins80_twoLevel_C_lt_tight (by norm_num)

/-- Lower bracket confirming `mpins-80-dev` has `C_K > 38.70` at `B = 2^32`. -/
theorem mpins80_twoLevel_C_gt : (3870 / 100 : ℚ) < epochRatio (2 ^ 32) mpins80RawP := by
  have hp1 : mpins80RawP < 1 := lt_trans mpins80RawP_lt_pMax (by unfold mpins80PMax; norm_num)
  have hlt := mul_lt_epochRatio (B := 2 ^ 32) (by decide +kernel) mpins80RawP_pos hp1
  have hBp : (3870 / 100 : ℚ) < ((2 ^ 32 : ℕ) : ℚ) * mpins80RawP := by
    unfold mpins80RawP
    have hmul : (3870 : ℚ) / 100 <
        ((2 ^ 32 * pptRawThetaNum pptD80 : ℕ) : ℚ) / ((secpQ ^ 8 : ℕ) : ℚ) :=
      rat_div_lt_div_of_nat' (pow_pos secpQ_pos 8) (by decide +kernel) (by decide +kernel)
    push_cast at hmul
    simpa [mul_div_assoc] using hmul
  exact lt_trans hBp hlt

/-- **Division-free epoch ratio bound for `mpins-80-dev` at `B = 2^32`:** holds for every
`0 ≤ p ≤ mpins80PMax`. -/
theorem mpins80_twoLevel_ratio_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ mpins80PMax) :
    ((2 ^ 32 : ℕ) : ℚ) * p ≤ (3871 / 100 : ℚ) * (1 - (1 - p) ^ (2 ^ 32)) :=
  epoch_ratio_le_of_cert (m := 16) (q := 2 ^ 28) (r := 1) (sNum := 3419) (sDen := 1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    mpins80_B32_s_cert mpins80_B32_c_cert hp0 hple

/-- **Crude Bernoulli bound for `mpins-80-dev` at `B = 2^32`:** `1 + B · p_max < 39.71`
(`< 5.312` bits). -/
theorem mpins80_twoLevel_bernoulli_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ mpins80PMax) :
    ((2 ^ 32 : ℕ) : ℚ) * p ≤ (3971 / 100 : ℚ) * (1 - (1 - p) ^ (2 ^ 32)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 32) hp0 hple
    (by unfold mpins80PMax; norm_num) (by unfold mpins80PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `mpins-80-dev` at `B = 2^32`:
`log₂(38.71) < 5.275` bits (tight) and `log₂(39.71) < 5.312` bits (crude Bernoulli). -/
theorem mpins80_twoLevel_C_bits :
    ((3871 : ℚ) / 100) ^ 1000 < 2 ^ 5275
    ∧ ((3971 : ℚ) / 100) ^ 1000 < 2 ^ 5312 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-! ### 3. `tags-80` at `B = 2^32`, `B = 2^30`, and `B = 2^28`

Exact raw `p_raw ≈ 1.654071 × 10⁻⁸ = 2^(-25.849404)`.
- At `B = 2^32`: `B · p_raw ≈ 71.041800`, tight `71.04 < C_K ≈ 71.041800 < 71.05 < 71.07`
  (`log₂ C_K ≈ 6.1506 < 6.151` bits); crude `1 + B · p_max < 72.05` (`< 6.171` bits).
- At `B = 2^30`: `B · p_raw ≈ 17.760450`, tight `17.76 < C_K ≈ 17.760450 < 17.761`
  (`log₂ C_K ≈ 4.1506 < 4.151` bits); crude `1 + B · p_max < 18.761` (`< 4.230` bits).
- At `B = 2^28`: `B · p_raw ≈ 4.440112`, tight `C_K ≈ 4.493107 < 4.494 < 4.5`
  (`log₂ C_K ≈ 2.1677 < 2.169` bits); crude `1 + B · p_max < 5.441` (`< 2.444` bits).
-/

/-- **Tight `C_K` certificate for `tags-80` at `B = 2^32`:** `C_K < 71.05` (`< 6.151` bits). -/
theorem tags80_twoLevel_C_lt_tight : epochRatio (2 ^ 32) tags80RawP < 7105 / 100 :=
  epochRatio_lt_of_cert (m := 16) (q := 2 ^ 28) (r := 1) (sNum := 544) (sDen := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags80_B32_s_cert tags80_B32_c_cert tags80RawP_pos tags80RawP_lt_pMax.le

/-- Plan-W4 headline bound for `tags-80` at `B = 2^32`: `C_K < 71.07`. -/
theorem tags80_twoLevel_C_lt : epochRatio (2 ^ 32) tags80RawP < 7107 / 100 :=
  lt_trans tags80_twoLevel_C_lt_tight (by norm_num)

/-- Lower bracket confirming `tags-80` has `C_K > 71.04` at `B = 2^32`. -/
theorem tags80_twoLevel_C_gt : (7104 / 100 : ℚ) < epochRatio (2 ^ 32) tags80RawP := by
  have hp1 : tags80RawP < 1 := lt_trans tags80RawP_lt_pMax (by unfold tags80PMax; norm_num)
  have hlt := mul_lt_epochRatio (B := 2 ^ 32) (by decide +kernel) tags80RawP_pos hp1
  have hBp : (7104 / 100 : ℚ) < ((2 ^ 32 : ℕ) : ℚ) * tags80RawP := by
    unfold tags80RawP
    have hmul : (7104 : ℚ) / 100 <
        ((2 ^ 32 * tag113RawThetaNum pptD80 : ℕ) : ℚ) / ((secpQ ^ 8 : ℕ) : ℚ) :=
      rat_div_lt_div_of_nat' (pow_pos secpQ_pos 8) (by decide +kernel) (by decide +kernel)
    push_cast at hmul
    simpa [mul_div_assoc] using hmul
  exact lt_trans hBp hlt

/-- **Division-free epoch ratio bound for `tags-80` at `B = 2^32`:** holds for every
`0 ≤ p ≤ tags80PMax`. -/
theorem tags80_twoLevel_ratio_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags80PMax) :
    ((2 ^ 32 : ℕ) : ℚ) * p ≤ (7105 / 100 : ℚ) * (1 - (1 - p) ^ (2 ^ 32)) :=
  epoch_ratio_le_of_cert (m := 16) (q := 2 ^ 28) (r := 1) (sNum := 544) (sDen := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags80_B32_s_cert tags80_B32_c_cert hp0 hple

/-- **Crude Bernoulli bound for `tags-80` at `B = 2^32`:** `1 + B · p_max < 72.05` (`< 6.171` bits). -/
theorem tags80_twoLevel_bernoulli_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags80PMax) :
    ((2 ^ 32 : ℕ) : ℚ) * p ≤ (7205 / 100 : ℚ) * (1 - (1 - p) ^ (2 ^ 32)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 32) hp0 hple
    (by unfold tags80PMax; norm_num) (by unfold tags80PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `tags-80` at `B = 2^32`:
`log₂(71.05) < 6.151` bits (tight) and `log₂(72.05) < 6.171` bits (crude Bernoulli). -/
theorem tags80_twoLevel_C_bits :
    ((7105 : ℚ) / 100) ^ 1000 < 2 ^ 6151
    ∧ ((7205 : ℚ) / 100) ^ 1000 < 2 ^ 6171 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-- **Tight `C_K` certificate for `tags-80` at `B = 2^30`:** `C_K < 17.761` (`< 4.151` bits). -/
theorem tags80_twoLevel_C_B30 : epochRatio (2 ^ 30) tags80RawP < 17761 / 1000 :=
  epochRatio_lt_of_cert (m := 16) (q := 2 ^ 26) (r := 2) (sNum := 272) (sDen := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags80_B30_s_cert tags80_B30_c_cert tags80RawP_pos tags80RawP_lt_pMax.le

/-- Lower bracket confirming `tags-80` has `C_K > 17.76` at `B = 2^30`. -/
theorem tags80_twoLevel_C_B30_gt : (1776 / 100 : ℚ) < epochRatio (2 ^ 30) tags80RawP := by
  have hp1 : tags80RawP < 1 := lt_trans tags80RawP_lt_pMax (by unfold tags80PMax; norm_num)
  have hlt := mul_lt_epochRatio (B := 2 ^ 30) (by decide +kernel) tags80RawP_pos hp1
  have hBp : (1776 / 100 : ℚ) < ((2 ^ 30 : ℕ) : ℚ) * tags80RawP := by
    unfold tags80RawP
    have hmul : (1776 : ℚ) / 100 <
        ((2 ^ 30 * tag113RawThetaNum pptD80 : ℕ) : ℚ) / ((secpQ ^ 8 : ℕ) : ℚ) :=
      rat_div_lt_div_of_nat' (pow_pos secpQ_pos 8) (by decide +kernel) (by decide +kernel)
    push_cast at hmul
    simpa [mul_div_assoc] using hmul
  exact lt_trans hBp hlt

/-- **Division-free epoch ratio bound for `tags-80` at `B = 2^30`:** holds for every
`0 ≤ p ≤ tags80PMax`. -/
theorem tags80_twoLevel_ratio_B30_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags80PMax) :
    ((2 ^ 30 : ℕ) : ℚ) * p ≤ (17761 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 30)) :=
  epoch_ratio_le_of_cert (m := 16) (q := 2 ^ 26) (r := 2) (sNum := 272) (sDen := 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags80_B30_s_cert tags80_B30_c_cert hp0 hple

/-- **Crude Bernoulli bound for `tags-80` at `B = 2^30`:** `1 + B · p_max < 18.761`
(`< 4.230` bits). -/
theorem tags80_twoLevel_bernoulli_B30_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags80PMax) :
    ((2 ^ 30 : ℕ) : ℚ) * p ≤ (18761 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 30)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 30) hp0 hple
    (by unfold tags80PMax; norm_num) (by unfold tags80PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `tags-80` at `B = 2^30`:
`log₂(17.761) < 4.151` bits (tight) and `log₂(18.761) < 4.230` bits (crude Bernoulli). -/
theorem tags80_twoLevel_C_B30_bits :
    ((17761 : ℚ) / 1000) ^ 1000 < 2 ^ 4151
    ∧ ((18761 : ℚ) / 1000) ^ 1000 < 2 ^ 4230 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-- **Tight `C_K` certificate for `tags-80` at `B = 2^28`:** `C_K < 4.494` (`< 2.169` bits). -/
theorem tags80_twoLevel_C_B28_tight : epochRatio (2 ^ 28) tags80RawP < 4494 / 1000 :=
  epochRatio_lt_of_cert (m := 4) (q := 2 ^ 26) (r := 5) (sNum := 3031) (sDen := 1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags80_B28_s_cert tags80_B28_c_cert tags80RawP_pos tags80RawP_lt_pMax.le

/-- Plan-W4 headline bound for `tags-80` at `B = 2^28`: `C_K < 4.5` (`< 2.170` bits). -/
theorem tags80_twoLevel_C_B28 : epochRatio (2 ^ 28) tags80RawP < 45 / 10 :=
  lt_trans tags80_twoLevel_C_B28_tight (by norm_num)

/-- **Division-free epoch ratio bound for `tags-80` at `B = 2^28`:** holds for every
`0 ≤ p ≤ tags80PMax`. -/
theorem tags80_twoLevel_ratio_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags80PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (4494 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  epoch_ratio_le_of_cert (m := 4) (q := 2 ^ 26) (r := 5) (sNum := 3031) (sDen := 1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags80_B28_s_cert tags80_B28_c_cert hp0 hple

/-- **Crude Bernoulli bound for `tags-80` at `B = 2^28`:** `1 + B · p_max < 5.441`
(`< 2.444` bits). -/
theorem tags80_twoLevel_bernoulli_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags80PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (5441 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 28) hp0 hple
    (by unfold tags80PMax; norm_num) (by unfold tags80PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `tags-80` at `B = 2^28`:
`log₂(4.494) < 2.169` bits (tight), `log₂(4.5) < 2.170` bits, and
`log₂(5.441) < 2.444` bits (crude Bernoulli). -/
theorem tags80_twoLevel_C_B28_bits :
    ((4494 : ℚ) / 1000) ^ 1000 < 2 ^ 2169
    ∧ ((45 : ℚ) / 10) ^ 1000 < 2 ^ 2170
    ∧ ((5441 : ℚ) / 1000) ^ 1000 < 2 ^ 2444 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-! ### 4. `tags-88` (88-bit level) at `B = 2^32`

Exact raw `p_raw ≈ 6.461214 × 10⁻¹¹ = 2^(-33.849404)`, `B · p_raw ≈ 0.277507`.
- Tight epoch constant: `C_K ≈ 1.145163 < 1.146` (`log₂ C_K ≈ 0.1956 < 0.197` bits).
- Crude Bernoulli bound: `1 + B · p_max = 1.277508 < 1.278` (`log₂ ≈ 0.3533 < 0.354` bits).
-/

/-- **Tight `C_K` certificate for `tags-88` at `B = 2^32`:** `C_K < 1.146` (`< 0.197` bits). -/
theorem tags88_twoLevel_C_lt : epochRatio (2 ^ 32) tags88RawP < 1146 / 1000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 32) (r := 4) (sNum := 13198) (sDen := 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags88_B32_s_cert tags88_B32_c_cert tags88RawP_pos tags88RawP_lt_pMax.le

/-- **Division-free epoch ratio bound for `tags-88` at `B = 2^32`:** holds for every
`0 ≤ p ≤ tags88PMax`. -/
theorem tags88_twoLevel_ratio_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags88PMax) :
    ((2 ^ 32 : ℕ) : ℚ) * p ≤ (1146 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 32)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 32) (r := 4) (sNum := 13198) (sDen := 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags88_B32_s_cert tags88_B32_c_cert hp0 hple

/-- **Crude Bernoulli bound for `tags-88` at `B = 2^32`:** `1 + B · p_max < 1.278`
(`< 0.354` bits). -/
theorem tags88_twoLevel_bernoulli_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags88PMax) :
    ((2 ^ 32 : ℕ) : ℚ) * p ≤ (1278 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 32)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 32) hp0 hple
    (by unfold tags88PMax; norm_num) (by unfold tags88PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `tags-88` at `B = 2^32`:
`log₂(1.146) < 0.197` bits (tight) and `log₂(1.278) < 0.354` bits (crude Bernoulli). -/
theorem tags88_twoLevel_C_bits :
    ((1146 : ℚ) / 1000) ^ 1000 < 2 ^ 197
    ∧ ((1278 : ℚ) / 1000) ^ 1000 < 2 ^ 354 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-! ### 5. `tags-80-v2` (dual-bank `N = 114, K = 41, N_SHARED = 73`) at `B = 2^28` and `B = 2^24`

Exact dual-bank raw `p_raw = (2·(114)_8 - (73)_8) ∏ a_i / q^8 ≈ 3.514363 × 10⁻⁸ = 2^(-24.762162)`.
- At `B = 2^28`: `B · p_raw ≈ 9.433795`, tight `9.433 < C_K ≈ 9.434550 < 9.4346`
  (`log₂ C_K ≈ 3.2380 < 3.238` bits); crude `1 + B · p_max = 10.4338 < 10.434` (`< 3.384` bits).
- At `B = 2^24`: `B · p_raw ≈ 0.589612`, tight `C_K ≈ 1.323610 < 1.324`
  (`log₂ C_K ≈ 0.4045 < 0.405` bits); crude `1 + B · p_max = 1.5896125 < 1.590` (`< 0.670` bits).
-/

/-- Exact raw dual-bank per-challenge probability for `tags-80-v2`
(`N = 114, K = 41, N_SHARED = 73, d = [59, 59, 59, 59, 59, 57, 58, 59]`). -/
def tags80V2RawP : ℚ := (dualBank114RawThetaNum tagsV2D80 : ℚ) / (secpQ : ℚ) ^ 8

/-- Compact rational upper bound on `tags80V2RawP`: `1509408 / (10^4 · 2^32) ≈ 3.514364 × 10⁻⁸`
(so `2^28 · tags80V2PMax = 9.4338` and `2^24 · tags80V2PMax = 0.5896125`). -/
def tags80V2PMax : ℚ := (1509408 : ℚ) / ((10 ^ 4 * 2 ^ 32 : ℕ) : ℚ)

/-- Exact raw dual-bank per-challenge probability for `tags-88-v2`
(`N = 114, K = 41, N_SHARED = 73, d = [58, 59, 59, 59, 59, 57, 58, 59]`). -/
def tags88V2RawP : ℚ := (dualBank114RawThetaNum tagsV2D88 : ℚ) / (secpQ : ℚ) ^ 8

/-- Compact rational upper bound on `tags88V2RawP`: `589613 / (10^6 · 2^32) ≈ 1.372800 × 10⁻¹⁰`
(so `2^28 · tags88V2PMax = 0.0368508125`). -/
def tags88V2PMax : ℚ := (589613 : ℚ) / ((10 ^ 6 * 2 ^ 32 : ℕ) : ℚ)

theorem tags80V2RawP_pos : 0 < tags80V2RawP := by
  unfold tags80V2RawP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 8)

theorem tags88V2RawP_pos : 0 < tags88V2RawP := by
  unfold tags88V2RawP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 8)

/-- Kernel-checked rational upper bound `tags80V2RawP < tags80V2PMax`. -/
theorem tags80V2RawP_lt_pMax : tags80V2RawP < tags80V2PMax := by
  unfold tags80V2RawP tags80V2PMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 8) (by decide +kernel) (by decide +kernel)

/-- Power-of-two upper bound `tags80V2RawP < 2^(-24.762)` from
`DualBank114.dualBank114_raw_nonce_counts`. -/
theorem tags80V2RawP_lt_pow2 : tags80V2RawP ^ 1000 * 2 ^ 24762 < 1 := by
  unfold tags80V2RawP
  rw [← Nat.cast_pow]
  exact ratio_pow_lt_one (pow_pos secpQ_pos 8) dualBank114_raw_nonce_counts.1.1

/-- Kernel-checked rational upper bound `tags88V2RawP < tags88V2PMax`. -/
theorem tags88V2RawP_lt_pMax : tags88V2RawP < tags88V2PMax := by
  unfold tags88V2RawP tags88V2PMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 8) (by decide +kernel) (by decide +kernel)

/-- Power-of-two upper bound `tags88V2RawP < 2^(-32.762)` from
`DualBank114.dualBank114_raw_nonce_counts`. -/
theorem tags88V2RawP_lt_pow2 : tags88V2RawP ^ 1000 * 2 ^ 32762 < 1 := by
  unfold tags88V2RawP
  rw [← Nat.cast_pow]
  exact ratio_pow_lt_one (pow_pos secpQ_pos 8) dualBank114_raw_nonce_counts.2.1

private theorem tags80V2_B28_s_cert :
    3247 * (10 ^ 4 * 2 ^ 32) ^ 5 ≤ 1000 * binomSumNum (2 ^ 25) 5 1509408 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags80V2_B28_c_cert :
    2 ^ 28 * 1509408 * 3247 ^ 8 * 10000 + 94346 * (10 ^ 4 * 2 ^ 32) * 1000 ^ 8
      < 94346 * (10 ^ 4 * 2 ^ 32) * 3247 ^ 8 := by
  decide +kernel

private theorem tags80V2_B24_s_cert :
    18030 * (10 ^ 4 * 2 ^ 32) ^ 5 ≤ 10000 * binomSumNum (2 ^ 24) 5 1509408 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags80V2_B24_c_cert :
    2 ^ 24 * 1509408 * 18030 ^ 1 * 1000 + 1324 * (10 ^ 4 * 2 ^ 32) * 10000 ^ 1
      < 1324 * (10 ^ 4 * 2 ^ 32) * 18030 ^ 1 := by
  decide +kernel

private theorem tags88V2_B28_s_cert :
    10375382 * (10 ^ 6 * 2 ^ 32) ^ 4
      ≤ 10 ^ 7 * binomSumNum (2 ^ 28) 4 589613 (10 ^ 6 * 2 ^ 32) := by
  decide +kernel

private theorem tags88V2_B28_c_cert :
    2 ^ 28 * 589613 * 10375382 ^ 1 * 100000 + 101854 * (10 ^ 6 * 2 ^ 32) * (10 ^ 7) ^ 1
      < 101854 * (10 ^ 6 * 2 ^ 32) * 10375382 ^ 1 := by
  decide +kernel

/-- **Tight `C_K` certificate for `tags-80-v2` at `B = 2^28`:** `C_K < 9.4346` (`< 3.238` bits). -/
theorem tags80V2_twoLevel_C_B28_lt : epochRatio (2 ^ 28) tags80V2RawP < 94346 / 10000 :=
  epochRatio_lt_of_cert (m := 8) (q := 2 ^ 25) (r := 5) (sNum := 3247) (sDen := 1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags80V2_B28_s_cert tags80V2_B28_c_cert tags80V2RawP_pos
    tags80V2RawP_lt_pMax.le

/-- Lower bracket confirming `tags-80-v2` has `C_K > 9.433` at `B = 2^28`. -/
theorem tags80V2_twoLevel_C_B28_gt : (9433 / 1000 : ℚ) < epochRatio (2 ^ 28) tags80V2RawP := by
  have hp1 : tags80V2RawP < 1 := lt_trans tags80V2RawP_lt_pMax (by unfold tags80V2PMax; norm_num)
  have hlt := mul_lt_epochRatio (B := 2 ^ 28) (by decide +kernel) tags80V2RawP_pos hp1
  have hBp : (9433 / 1000 : ℚ) < ((2 ^ 28 : ℕ) : ℚ) * tags80V2RawP := by
    unfold tags80V2RawP
    have hmul : (9433 : ℚ) / 1000 <
        ((2 ^ 28 * dualBank114RawThetaNum tagsV2D80 : ℕ) : ℚ) / ((secpQ ^ 8 : ℕ) : ℚ) :=
      rat_div_lt_div_of_nat' (pow_pos secpQ_pos 8) (by decide +kernel) (by decide +kernel)
    push_cast at hmul
    simpa [mul_div_assoc] using hmul
  exact lt_trans hBp hlt

/-- **Division-free epoch ratio bound for `tags-80-v2` at `B = 2^28`:** holds for every
`0 ≤ p ≤ tags80V2PMax` (including `p = 0` and any filtered/single-bank `p_K ≤ tags80V2RawP`). -/
theorem tags80V2_twoLevel_ratio_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags80V2PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (94346 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  epoch_ratio_le_of_cert (m := 8) (q := 2 ^ 25) (r := 5) (sNum := 3247) (sDen := 1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags80V2_B28_s_cert tags80V2_B28_c_cert hp0 hple

/-- **Crude Bernoulli bound for `tags-80-v2` at `B = 2^28`:** `1 + B · p_max < 10.434`
(`< 3.384` bits). -/
theorem tags80V2_twoLevel_bernoulli_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags80V2PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (10434 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 28) hp0 hple
    (by unfold tags80V2PMax; norm_num) (by unfold tags80V2PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `tags-80-v2` at `B = 2^28`:
`log₂(9.4346) < 3.238` bits (tight) and `log₂(10.434) < 3.384` bits (crude Bernoulli). -/
theorem tags80V2_twoLevel_C_B28_bits :
    ((94346 : ℚ) / 10000) ^ 1000 < 2 ^ 3238
    ∧ ((10434 : ℚ) / 1000) ^ 1000 < 2 ^ 3384 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-- **Tight `C_K` certificate for `tags-80-v2` at `B = 2^24`:** `C_K < 1.324` (`< 0.405` bits). -/
theorem tags80V2_twoLevel_C_B24_lt : epochRatio (2 ^ 24) tags80V2RawP < 1324 / 1000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 24) (r := 5) (sNum := 18030) (sDen := 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags80V2_B24_s_cert tags80V2_B24_c_cert tags80V2RawP_pos
    tags80V2RawP_lt_pMax.le

/-- **Division-free epoch ratio bound for `tags-80-v2` at `B = 2^24`:** holds for every
`0 ≤ p ≤ tags80V2PMax`. -/
theorem tags80V2_twoLevel_ratio_B24_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags80V2PMax) :
    ((2 ^ 24 : ℕ) : ℚ) * p ≤ (1324 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 24)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 24) (r := 5) (sNum := 18030) (sDen := 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags80V2_B24_s_cert tags80V2_B24_c_cert hp0 hple

/-- **Crude Bernoulli bound for `tags-80-v2` at `B = 2^24`:** `1 + B · p_max < 1.590`
(`< 0.670` bits). -/
theorem tags80V2_twoLevel_bernoulli_B24_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags80V2PMax) :
    ((2 ^ 24 : ℕ) : ℚ) * p ≤ (1590 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 24)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 24) hp0 hple
    (by unfold tags80V2PMax; norm_num) (by unfold tags80V2PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `tags-80-v2` at `B = 2^24`:
`log₂(1.324) < 0.405` bits (tight) and `log₂(1.590) < 0.670` bits (crude Bernoulli). -/
theorem tags80V2_twoLevel_C_B24_bits :
    ((1324 : ℚ) / 1000) ^ 1000 < 2 ^ 405
    ∧ ((1590 : ℚ) / 1000) ^ 1000 < 2 ^ 670 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-! ### 6. `tags-88-v2` (dual-bank `N = 114, K = 41, N_SHARED = 73`) at `B = 2^28`

Exact dual-bank raw `p_raw ≈ 1.372798 × 10⁻¹⁰ = 2^(-32.762162)`, `B · p_raw ≈ 0.036851`.
- Tight epoch constant: `C_K ≈ 1.018539 < 1.01854` (`log₂ C_K ≈ 0.0265 < 0.027` bits).
- Crude Bernoulli bound: `1 + B · p_max = 1.036851 < 1.0369` (`log₂ ≈ 0.0522 < 0.053` bits).
-/

/-- **Tight `C_K` certificate for `tags-88-v2` at `B = 2^28`:** `C_K < 1.01854` (`< 0.027` bits). -/
theorem tags88V2_twoLevel_C_B28_lt : epochRatio (2 ^ 28) tags88V2RawP < 101854 / 100000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 28) (r := 4) (sNum := 10375382) (sDen := 10 ^ 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags88V2_B28_s_cert tags88V2_B28_c_cert tags88V2RawP_pos
    tags88V2RawP_lt_pMax.le

/-- **Division-free epoch ratio bound for `tags-88-v2` at `B = 2^28`:** holds for every
`0 ≤ p ≤ tags88V2PMax`. -/
theorem tags88V2_twoLevel_ratio_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags88V2PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (101854 / 100000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 28) (r := 4) (sNum := 10375382) (sDen := 10 ^ 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags88V2_B28_s_cert tags88V2_B28_c_cert hp0 hple

/-- **Crude Bernoulli bound for `tags-88-v2` at `B = 2^28`:** `1 + B · p_max < 1.0369`
(`< 0.053` bits). -/
theorem tags88V2_twoLevel_bernoulli_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags88V2PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (10369 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 28) hp0 hple
    (by unfold tags88V2PMax; norm_num) (by unfold tags88V2PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `tags-88-v2` at `B = 2^28`:
`log₂(1.01854) < 0.027` bits (tight) and `log₂(1.0369) < 0.053` bits (crude Bernoulli). -/
theorem tags88V2_twoLevel_C_B28_bits :
    ((101854 : ℚ) / 100000) ^ 1000 < 2 ^ 27
    ∧ ((10369 : ℚ) / 10000) ^ 1000 < 2 ^ 53 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-! ### 7. `tags-87` (single-bank `N = 84, H = 9, g = 5`) at `B = 2^28` and `B = 2^24`

Exact raw `p_raw = (84)_9 ∏ a_i / q^9 ≈ 8.334212 × 10⁻¹⁰ = 2^(-30.160235)`.
- At `B = 2^28`: `B · p_raw ≈ 0.223720`, tight `C_K ≈ 1.116027 < 1.117`
  (`log₂ C_K ≈ 0.1584 < 0.160` bits); crude `1 + B · p_max = 1.223720 < 1.224` (`< 0.292` bits).
- At `B = 2^24`: `B · p_raw ≈ 0.013982`, tight `C_K ≈ 1.007008 < 1.0071`
  (`log₂ C_K ≈ 0.0101 < 0.011` bits); crude `1 + B · p_max = 1.013982 < 1.014` (`< 0.021` bits).
-/

/-- Exact raw single-bank per-challenge probability for `tags-87`
(`N = 84, H = 9, d = [58, 59, 59, 59, 59, 59, 57, 59, 59]`). -/
def tags87RawP : ℚ := (multiPins84RawThetaNum tags87D87 : ℚ) / (secpQ : ℚ) ^ 9

/-- Compact rational upper bound on `tags87RawP`: `3579517 / (10^6 · 2^32) ≈ 8.334212 × 10⁻¹⁰`
(so `2^28 · tags87PMax = 0.2237198125` and `2^24 · tags87PMax = 0.01398248828125`). -/
def tags87PMax : ℚ := (3579517 : ℚ) / ((10 ^ 6 * 2 ^ 32 : ℕ) : ℚ)

theorem tags87RawP_pos : 0 < tags87RawP := by
  unfold tags87RawP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 9)

/-- Kernel-checked rational upper bound `tags87RawP < tags87PMax`. -/
theorem tags87RawP_lt_pMax : tags87RawP < tags87PMax := by
  unfold tags87RawP tags87PMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 9) (by decide +kernel) (by decide +kernel)

/-- Power-of-two upper bound `tags87RawP < 2^(-30.160)` from
`MultiPins84.multiPins84_raw_nonce_counts`. -/
theorem tags87RawP_lt_pow2 : tags87RawP ^ 1000 * 2 ^ 30160 < 1 := by
  unfold tags87RawP
  rw [← Nat.cast_pow]
  exact ratio_pow_lt_one (pow_pos secpQ_pos 9) multiPins84_raw_nonce_counts.1

private theorem tags87_B28_s_cert :
    125071 * (10 ^ 6 * 2 ^ 32) ^ 4
      ≤ 100000 * binomSumNum (2 ^ 28) 4 3579517 (10 ^ 6 * 2 ^ 32) := by
  decide +kernel

private theorem tags87_B28_c_cert :
    2 ^ 28 * 3579517 * 125071 ^ 1 * 1000 + 1117 * (10 ^ 6 * 2 ^ 32) * 100000 ^ 1
      < 1117 * (10 ^ 6 * 2 ^ 32) * 125071 ^ 1 := by
  decide +kernel

private theorem tags87_B24_s_cert :
    10140806 * (10 ^ 6 * 2 ^ 32) ^ 3
      ≤ 10 ^ 7 * binomSumNum (2 ^ 24) 3 3579517 (10 ^ 6 * 2 ^ 32) := by
  decide +kernel

private theorem tags87_B24_c_cert :
    2 ^ 24 * 3579517 * 10140806 ^ 1 * 10000 + 10071 * (10 ^ 6 * 2 ^ 32) * (10 ^ 7) ^ 1
      < 10071 * (10 ^ 6 * 2 ^ 32) * 10140806 ^ 1 := by
  decide +kernel

/-- **Tight `C_K` certificate for `tags-87` at `B = 2^28`:** `C_K < 1.117` (`< 0.160` bits). -/
theorem tags87_twoLevel_C_B28_lt : epochRatio (2 ^ 28) tags87RawP < 1117 / 1000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 28) (r := 4) (sNum := 125071) (sDen := 100000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags87_B28_s_cert tags87_B28_c_cert tags87RawP_pos
    tags87RawP_lt_pMax.le

/-- **Division-free epoch ratio bound for `tags-87` at `B = 2^28`:** holds for every
`0 ≤ p ≤ tags87PMax` (including `p = 0` and any filtered `p_K ≤ tags87RawP`). -/
theorem tags87_twoLevel_ratio_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags87PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (1117 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 28) (r := 4) (sNum := 125071) (sDen := 100000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags87_B28_s_cert tags87_B28_c_cert hp0 hple

/-- **Crude Bernoulli bound for `tags-87` at `B = 2^28`:** `1 + B · p_max < 1.224`
(`< 0.292` bits). -/
theorem tags87_twoLevel_bernoulli_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags87PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (1224 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 28) hp0 hple
    (by unfold tags87PMax; norm_num) (by unfold tags87PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `tags-87` at `B = 2^28`:
`log₂(1.117) < 0.160` bits (tight) and `log₂(1.224) < 0.292` bits (crude Bernoulli). -/
theorem tags87_twoLevel_C_B28_bits :
    ((1117 : ℚ) / 1000) ^ 1000 < 2 ^ 160
    ∧ ((1224 : ℚ) / 1000) ^ 1000 < 2 ^ 292 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-- **Tight `C_K` certificate for `tags-87` at `B = 2^24`:** `C_K < 1.0071` (`< 0.011` bits). -/
theorem tags87_twoLevel_C_B24_lt : epochRatio (2 ^ 24) tags87RawP < 10071 / 10000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 24) (r := 3) (sNum := 10140806) (sDen := 10 ^ 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags87_B24_s_cert tags87_B24_c_cert tags87RawP_pos
    tags87RawP_lt_pMax.le

/-- **Division-free epoch ratio bound for `tags-87` at `B = 2^24`:** holds for every
`0 ≤ p ≤ tags87PMax`. -/
theorem tags87_twoLevel_ratio_B24_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags87PMax) :
    ((2 ^ 24 : ℕ) : ℚ) * p ≤ (10071 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 24)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 24) (r := 3) (sNum := 10140806) (sDen := 10 ^ 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags87_B24_s_cert tags87_B24_c_cert hp0 hple

/-- **Crude Bernoulli bound for `tags-87` at `B = 2^24`:** `1 + B · p_max < 1.014`
(`< 0.021` bits). -/
theorem tags87_twoLevel_bernoulli_B24_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags87PMax) :
    ((2 ^ 24 : ℕ) : ℚ) * p ≤ (1014 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 24)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 24) hp0 hple
    (by unfold tags87PMax; norm_num) (by unfold tags87PMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `tags-87` at `B = 2^24`:
`log₂(1.0071) < 0.011` bits (tight) and `log₂(1.014) < 0.021` bits (crude Bernoulli). -/
theorem tags87_twoLevel_C_B24_bits :
    ((10071 : ℚ) / 10000) ^ 1000 < 2 ^ 11
    ∧ ((1014 : ℚ) / 1000) ^ 1000 < 2 ^ 21 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-! ### 8. `tags-79-h256-turbo` (single-bank `N = 84, H = 9, g = 5`) at `B = 2^20` and `B = 2^22`

Exact raw `p_raw = (84)_9 ∏ a_i / q^9 ≈ 2.133558 × 10⁻⁷ = 2^(-22.160235)` (`256×` higher than
`tags-87` / `tags-87-h256`).
- At `B = 2^20`: `B · p_raw ≈ 0.223720`, tight `C_K ≈ 1.116027 < 1.117`
  (`log₂ C_K ≈ 0.1584 < 0.160` bits); crude `1 + B · p_max = 1.223720 < 1.224` (`< 0.292` bits).
- At `B = 2^22`: `B · p_raw ≈ 0.894879`, tight `C_K ≈ 1.513300 < 1.514`
  (`log₂ C_K ≈ 0.5977 < 0.599` bits); crude `1 + B · p_max = 1.894879 < 1.895` (`< 0.923` bits).
-/

/-- Exact raw single-bank per-challenge probability for `tags-79-h256-turbo`
(`N = 84, H = 9, d = [58, 59, 59, 59, 59, 59, 58, 59, 59]`). -/
def tags79TurboRawP : ℚ := (multiPins84RawThetaNum tags79TurboD : ℚ) / (secpQ : ℚ) ^ 9

/-- Compact rational upper bound on `tags79TurboRawP`: `9163564 / (10^4 · 2^32) ≈ 2.133558 × 10⁻⁷`
(so `2^20 · tags79TurboPMax = 0.22371982421875` and `2^22 · tags79TurboPMax = 0.894879296875`). -/
def tags79TurboPMax : ℚ := (9163564 : ℚ) / ((10 ^ 4 * 2 ^ 32 : ℕ) : ℚ)

theorem tags79TurboRawP_pos : 0 < tags79TurboRawP := by
  unfold tags79TurboRawP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 9)

/-- Kernel-checked rational upper bound `tags79TurboRawP < tags79TurboPMax`. -/
theorem tags79TurboRawP_lt_pMax : tags79TurboRawP < tags79TurboPMax := by
  unfold tags79TurboRawP tags79TurboPMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 9) (by decide +kernel) (by decide +kernel)

/-- Power-of-two upper bound `tags79TurboRawP < 2^(-22.160)` from
`MultiPins84.multiPins84_raw_nonce_counts_79Turbo`. -/
theorem tags79TurboRawP_lt_pow2 : tags79TurboRawP ^ 1000 * 2 ^ 22160 < 1 := by
  unfold tags79TurboRawP
  rw [← Nat.cast_pow]
  exact ratio_pow_lt_one (pow_pos secpQ_pos 9) multiPins84_raw_nonce_counts_79Turbo.1

private theorem tags79Turbo_B20_s_cert :
    125071 * (10 ^ 4 * 2 ^ 32) ^ 4
      ≤ 100000 * binomSumNum (2 ^ 20) 4 9163564 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags79Turbo_B20_c_cert :
    2 ^ 20 * 9163564 * 125071 ^ 1 * 1000 + 1117 * (10 ^ 4 * 2 ^ 32) * 100000 ^ 1
      < 1117 * (10 ^ 4 * 2 ^ 32) * 125071 ^ 1 := by
  decide +kernel

private theorem tags79Turbo_B22_s_cert :
    244693 * (10 ^ 4 * 2 ^ 32) ^ 6
      ≤ 100000 * binomSumNum (2 ^ 22) 6 9163564 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags79Turbo_B22_c_cert :
    2 ^ 22 * 9163564 * 244693 ^ 1 * 1000 + 1514 * (10 ^ 4 * 2 ^ 32) * 100000 ^ 1
      < 1514 * (10 ^ 4 * 2 ^ 32) * 244693 ^ 1 := by
  decide +kernel

/-- **Tight `C_K` certificate for `tags-79-h256-turbo` at `B = 2^20`:**
`C_K < 1.117` (`< 0.160` bits). -/
theorem tags79Turbo_twoLevel_C_B20_lt : epochRatio (2 ^ 20) tags79TurboRawP < 1117 / 1000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 20) (r := 4) (sNum := 125071) (sDen := 100000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags79Turbo_B20_s_cert tags79Turbo_B20_c_cert tags79TurboRawP_pos
    tags79TurboRawP_lt_pMax.le

/-- **Division-free epoch ratio bound for `tags-79-h256-turbo` at `B = 2^20`:** holds for every
`0 ≤ p ≤ tags79TurboPMax` (including `p = 0` and any filtered `p_K ≤ tags79TurboRawP`). -/
theorem tags79Turbo_twoLevel_ratio_B20_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags79TurboPMax) :
    ((2 ^ 20 : ℕ) : ℚ) * p ≤ (1117 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 20)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 20) (r := 4) (sNum := 125071) (sDen := 100000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags79Turbo_B20_s_cert tags79Turbo_B20_c_cert hp0 hple

/-- **Crude Bernoulli bound for `tags-79-h256-turbo` at `B = 2^20`:**
`1 + B · p_max < 1.224` (`< 0.292` bits). -/
theorem tags79Turbo_twoLevel_bernoulli_B20_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags79TurboPMax) :
    ((2 ^ 20 : ℕ) : ℚ) * p ≤ (1224 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 20)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 20) hp0 hple
    (by unfold tags79TurboPMax; norm_num) (by unfold tags79TurboPMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `tags-79-h256-turbo` at `B = 2^20`:
`log₂(1.117) < 0.160` bits (tight) and `log₂(1.224) < 0.292` bits (crude Bernoulli). -/
theorem tags79Turbo_twoLevel_C_B20_bits :
    ((1117 : ℚ) / 1000) ^ 1000 < 2 ^ 160
    ∧ ((1224 : ℚ) / 1000) ^ 1000 < 2 ^ 292 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-- **Tight `C_K` certificate for `tags-79-h256-turbo` at `B = 2^22`:**
`C_K < 1.514` (`< 0.599` bits). -/
theorem tags79Turbo_twoLevel_C_B22_lt : epochRatio (2 ^ 22) tags79TurboRawP < 1514 / 1000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 22) (r := 6) (sNum := 244693) (sDen := 100000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags79Turbo_B22_s_cert tags79Turbo_B22_c_cert tags79TurboRawP_pos
    tags79TurboRawP_lt_pMax.le

/-- **Division-free epoch ratio bound for `tags-79-h256-turbo` at `B = 2^22`:** holds for every
`0 ≤ p ≤ tags79TurboPMax`. -/
theorem tags79Turbo_twoLevel_ratio_B22_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags79TurboPMax) :
    ((2 ^ 22 : ℕ) : ℚ) * p ≤ (1514 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 22)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 22) (r := 6) (sNum := 244693) (sDen := 100000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags79Turbo_B22_s_cert tags79Turbo_B22_c_cert hp0 hple

/-- **Crude Bernoulli bound for `tags-79-h256-turbo` at `B = 2^22`:**
`1 + B · p_max < 1.895` (`< 0.923` bits). -/
theorem tags79Turbo_twoLevel_bernoulli_B22_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags79TurboPMax) :
    ((2 ^ 22 : ℕ) : ℚ) * p ≤ (1895 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 22)) :=
  bernoulli_epoch_ratio_of_le_const (2 ^ 22) hp0 hple
    (by unfold tags79TurboPMax; norm_num) (by unfold tags79TurboPMax; norm_num)

set_option maxRecDepth 100000 in
/-- Bit-loss certificates for `tags-79-h256-turbo` at `B = 2^22`:
`log₂(1.514) < 0.599` bits (tight) and `log₂(1.895) < 0.923` bits (crude Bernoulli). -/
theorem tags79Turbo_twoLevel_C_B22_bits :
    ((1514 : ℚ) / 1000) ^ 1000 < 2 ^ 599
    ∧ ((1895 : ℚ) / 1000) ^ 1000 < 2 ^ 923 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-! ### 9. `tags-87-h256` (single-bank `N = 84, H = 9, g = 5, D = [58, 59×5, 58, 59, 58]`) at `B = 2^28` and `B = 2^24`

Because `multiPins84RawThetaNum tags87H256D = multiPins84RawThetaNum tags87D87` identically
(`a_58^3 · a_59^6 = a_57 · a_58 · a_59^7`), `tags87H256RawP = tags87RawP ≈ 8.334212 × 10⁻¹⁰ =
2^(-30.160235)` and inherits the exact tight epoch-ratio bounds `< 1.117` (`< 0.160` bits) at
`B = 2^28` and `< 1.0071` (`< 0.011` bits) at `B = 2^24`.
-/

/-- Exact raw single-bank per-challenge probability for `tags-87-h256`
(`N = 84, H = 9, d = [58, 59, 59, 59, 59, 59, 58, 59, 58]`). -/
def tags87H256RawP : ℚ := (multiPins84RawThetaNum tags87H256D : ℚ) / (secpQ : ℚ) ^ 9

/-- Compact rational upper bound on `tags87H256RawP`: `3579517 / (10^6 · 2^32) = tags87PMax`. -/
def tags87H256PMax : ℚ := tags87PMax

/-- Exact equality `tags87H256RawP = tags87RawP`. -/
theorem tags87H256RawP_eq_tags87RawP : tags87H256RawP = tags87RawP := by
  unfold tags87H256RawP tags87RawP
  rw [multiPins84RawThetaNum_87H256_eq]

theorem tags87H256RawP_pos : 0 < tags87H256RawP := by
  rw [tags87H256RawP_eq_tags87RawP]
  exact tags87RawP_pos

/-- Kernel-checked rational upper bound `tags87H256RawP < tags87H256PMax`. -/
theorem tags87H256RawP_lt_pMax : tags87H256RawP < tags87H256PMax := by
  rw [tags87H256RawP_eq_tags87RawP]
  exact tags87RawP_lt_pMax

/-- Power-of-two upper bound `tags87H256RawP < 2^(-30.160)` from
`MultiPins84.multiPins84_raw_nonce_counts_87H256`. -/
theorem tags87H256RawP_lt_pow2 : tags87H256RawP ^ 1000 * 2 ^ 30160 < 1 := by
  rw [tags87H256RawP_eq_tags87RawP]
  exact tags87RawP_lt_pow2

/-- **Tight `C_K` certificate for `tags-87-h256` at `B = 2^28`:** `C_K < 1.117` (`< 0.160` bits). -/
theorem tags87H256_twoLevel_C_B28_lt : epochRatio (2 ^ 28) tags87H256RawP < 1117 / 1000 := by
  rw [tags87H256RawP_eq_tags87RawP]
  exact tags87_twoLevel_C_B28_lt

/-- **Division-free epoch ratio bound for `tags-87-h256` at `B = 2^28`:** holds for every
`0 ≤ p ≤ tags87H256PMax`. -/
theorem tags87H256_twoLevel_ratio_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags87H256PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (1117 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  tags87_twoLevel_ratio_B28_le hp0 hple

/-- **Crude Bernoulli bound for `tags-87-h256` at `B = 2^28`:** `1 + B · p_max < 1.224`
(`< 0.292` bits). -/
theorem tags87H256_twoLevel_bernoulli_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags87H256PMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (1224 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  tags87_twoLevel_bernoulli_B28_le hp0 hple

/-- Bit-loss certificates for `tags-87-h256` at `B = 2^28`:
`log₂(1.117) < 0.160` bits (tight) and `log₂(1.224) < 0.292` bits (crude Bernoulli). -/
theorem tags87H256_twoLevel_C_B28_bits :
    ((1117 : ℚ) / 1000) ^ 1000 < 2 ^ 160
    ∧ ((1224 : ℚ) / 1000) ^ 1000 < 2 ^ 292 :=
  tags87_twoLevel_C_B28_bits

/-- **Tight `C_K` certificate for `tags-87-h256` at `B = 2^24`:** `C_K < 1.0071`
(`< 0.011` bits). -/
theorem tags87H256_twoLevel_C_B24_lt : epochRatio (2 ^ 24) tags87H256RawP < 10071 / 10000 := by
  rw [tags87H256RawP_eq_tags87RawP]
  exact tags87_twoLevel_C_B24_lt

/-- **Division-free epoch ratio bound for `tags-87-h256` at `B = 2^24`:** holds for every
`0 ≤ p ≤ tags87H256PMax`. -/
theorem tags87H256_twoLevel_ratio_B24_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags87H256PMax) :
    ((2 ^ 24 : ℕ) : ℚ) * p ≤ (10071 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 24)) :=
  tags87_twoLevel_ratio_B24_le hp0 hple

/-- **Crude Bernoulli bound for `tags-87-h256` at `B = 2^24`:** `1 + B · p_max < 1.014`
(`< 0.021` bits). -/
theorem tags87H256_twoLevel_bernoulli_B24_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags87H256PMax) :
    ((2 ^ 24 : ℕ) : ℚ) * p ≤ (1014 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 24)) :=
  tags87_twoLevel_bernoulli_B24_le hp0 hple

/-- Bit-loss certificates for `tags-87-h256` at `B = 2^24`:
`log₂(1.0071) < 0.011` bits (tight) and `log₂(1.014) < 0.021` bits (crude Bernoulli). -/
theorem tags87H256_twoLevel_C_B24_bits :
    ((10071 : ℚ) / 10000) ^ 1000 < 2 ^ 11
    ∧ ((1014 : ℚ) / 1000) ^ 1000 < 2 ^ 21 :=
  tags87_twoLevel_C_B24_bits


/-! ### 10. Exact combinatorial `p_valid` tightened `C_K` certificates (zero Monte Carlo)

Replacing the raw falling-factorial tuple count by the exact kernel-proved combinatorial
valid-tuple count (`MultiPins84.multiPins84ValidTuples`, `DualBank114.dualBank114ValidTuples`,
`MultiPins113.tag113ValidTuples`) tightens `p_max` and `C_K` with zero script changes:

| Lock                 | Valid-tuple ratio | B      | Raw `C_K` (bits)       | Valid `C_K` (bits)               |
|----------------------|-------------------|--------|------------------------|----------------------------------|
| `tags-79-h256-turbo` | `67.3193%`        | `2^20` | `< 1.117` (`< 0.160 b`)| `< 1.0772` (`< 0.108 b`)         |
| `tags-79-h256-turbo` | `67.3193%`        | `2^21` | `—`                    | `< 1.1582` (`< 0.212 b < 0.25 b`)|
| `tags-79-h256-turbo` | `67.3193%`        | `2^22` | `< 1.514` (`< 0.599 b`)| `< 1.3314` (`< 0.413 b`)         |
| `tags-87` / `-h256`  | `67.3193%`        | `2^28` | `< 1.117` (`< 0.160 b`)| `< 1.0772` (`< 0.108 b`)         |
| `tags-87` / `-h256`  | `67.3193%`        | `2^24` | `< 1.0071` (`< 0.011 b`)| `< 1.0048` (`< 0.007 b`)        |
| `tags-80-v2`         | `86.6682%`        | `2^24` | `< 1.324` (`< 0.405 b`)| `< 1.2772` (`< 0.353 b < 0.354 b`)|
| `tags-80-v2`         | `86.6682%`        | `2^28` | `< 9.4346` (`< 3.238 b`)| `< 8.179` (`< 3.032 b`)         |
| `tags-80`            | `50.9826%`        | `2^28` | `< 4.494` (`< 2.169 b`)| `< 2.5264` (`< 1.338 b`, `-0.831 b`)|
| `tags-80`            | `50.9826%`        | `2^30` | `< 17.761` (`< 4.151 b`)| `< 9.056` (`< 3.179 b`)         |
| `tags-80`            | `50.9826%`        | `2^32` | `< 71.05` (`< 6.151 b`)| `< 36.22` (`< 5.179 b`)          |
-/

/-! #### 10a. `tags-79-h256-turbo` (`N = 84, H = 9, g = 5`, `67.3193%` valid) at `B = 2^20, 2^21, 2^22` -/

/-- Exact combinatorial valid-tuple per-challenge probability for `tags-79-h256-turbo`. -/
def tags79TurboValidP : ℚ := (multiPins84ValidThetaNum tags79TurboD : ℚ) / (secpQ : ℚ) ^ 9

/-- Compact rational upper bound on `tags79TurboValidP`:
`6168846 / (10^4 · 2^32) ≈ 1.43630 × 10⁻⁷`. -/
def tags79TurboValidPMax : ℚ := (6168846 : ℚ) / ((10 ^ 4 * 2 ^ 32 : ℕ) : ℚ)

theorem tags79TurboValidP_pos : 0 < tags79TurboValidP := by
  unfold tags79TurboValidP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 9)

theorem tags79TurboValidP_lt_pMax : tags79TurboValidP < tags79TurboValidPMax := by
  unfold tags79TurboValidP tags79TurboValidPMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 9) (by decide +kernel) (by decide +kernel)

private theorem tags79Turbo_valid_B20_s_cert :
    1162538 * (10 ^ 4 * 2 ^ 32) ^ 4
      ≤ 10 ^ 6 * binomSumNum (2 ^ 20) 4 6168846 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags79Turbo_valid_B20_c_cert :
    2 ^ 20 * 6168846 * 1162538 ^ 1 * 10000 + 10772 * (10 ^ 4 * 2 ^ 32) * (10 ^ 6) ^ 1
      < 10772 * (10 ^ 4 * 2 ^ 32) * 1162538 ^ 1 := by
  decide +kernel

private theorem tags79Turbo_valid_B21_s_cert :
    1351496 * (10 ^ 4 * 2 ^ 32) ^ 5
      ≤ 10 ^ 6 * binomSumNum (2 ^ 21) 5 6168846 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags79Turbo_valid_B21_c_cert :
    2 ^ 21 * 6168846 * 1351496 ^ 1 * 10000 + 11582 * (10 ^ 4 * 2 ^ 32) * (10 ^ 6) ^ 1
      < 11582 * (10 ^ 4 * 2 ^ 32) * 1351496 ^ 1 := by
  decide +kernel

private theorem tags79Turbo_valid_B22_s_cert :
    1826539 * (10 ^ 4 * 2 ^ 32) ^ 6
      ≤ 10 ^ 6 * binomSumNum (2 ^ 22) 6 6168846 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags79Turbo_valid_B22_c_cert :
    2 ^ 22 * 6168846 * 1826539 ^ 1 * 10000 + 13314 * (10 ^ 4 * 2 ^ 32) * (10 ^ 6) ^ 1
      < 13314 * (10 ^ 4 * 2 ^ 32) * 1826539 ^ 1 := by
  decide +kernel

/-- **Tightened `C_K` certificate for `tags-79-h256-turbo` at `B = 2^20`:**
`C_K < 1.0772` (`< 0.108` bits, down from `< 0.160` bits). -/
theorem tags79Turbo_twoLevel_C_valid_B20_lt :
    epochRatio (2 ^ 20) tags79TurboValidP < 10772 / 10000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 20) (r := 4) (sNum := 1162538) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags79Turbo_valid_B20_s_cert tags79Turbo_valid_B20_c_cert
    tags79TurboValidP_pos tags79TurboValidP_lt_pMax.le

theorem tags79Turbo_twoLevel_ratio_valid_B20_le {p : ℚ} (hp0 : 0 ≤ p)
    (hple : p ≤ tags79TurboValidPMax) :
    ((2 ^ 20 : ℕ) : ℚ) * p ≤ (10772 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 20)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 20) (r := 4) (sNum := 1162538) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags79Turbo_valid_B20_s_cert tags79Turbo_valid_B20_c_cert hp0 hple

set_option maxRecDepth 100000 in
/-- Bit-loss certificate for `tags-79-h256-turbo` at `B = 2^20`: `log₂(1.0772) < 0.108` bits. -/
theorem tags79Turbo_twoLevel_C_valid_B20_bits :
    ((10772 : ℚ) / 10000) ^ 1000 < 2 ^ 108 :=
  nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)

/-- **Tightened `C_K` certificate for `tags-79-h256-turbo` at `B = 2^21` (`EpochWidth::Bits21`):**
`C_K < 1.1582` (`< 0.212` bits `< 0.25` bits, halving GPU epoch switches while staying well below
the `0.25`-bit budget!). -/
theorem tags79Turbo_twoLevel_C_valid_B21_lt :
    epochRatio (2 ^ 21) tags79TurboValidP < 11582 / 10000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 21) (r := 5) (sNum := 1351496) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags79Turbo_valid_B21_s_cert tags79Turbo_valid_B21_c_cert
    tags79TurboValidP_pos tags79TurboValidP_lt_pMax.le

theorem tags79Turbo_twoLevel_ratio_valid_B21_le {p : ℚ} (hp0 : 0 ≤ p)
    (hple : p ≤ tags79TurboValidPMax) :
    ((2 ^ 21 : ℕ) : ℚ) * p ≤ (11582 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 21)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 21) (r := 5) (sNum := 1351496) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags79Turbo_valid_B21_s_cert tags79Turbo_valid_B21_c_cert hp0 hple

set_option maxRecDepth 100000 in
/-- Bit-loss certificate for `tags-79-h256-turbo` at `B = 2^21`:
`log₂(1.1582) < 0.212` bits (`< 0.25` bits). -/
theorem tags79Turbo_twoLevel_C_valid_B21_bits :
    ((11582 : ℚ) / 10000) ^ 1000 < 2 ^ 212
    ∧ ((11582 : ℚ) / 10000) ^ 100 < 2 ^ 25 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-- **Tightened `C_K` certificate for `tags-79-h256-turbo` at `B = 2^22`:**
`C_K < 1.3314` (`< 0.413` bits, down from `< 0.599` bits). -/
theorem tags79Turbo_twoLevel_C_valid_B22_lt :
    epochRatio (2 ^ 22) tags79TurboValidP < 13314 / 10000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 22) (r := 6) (sNum := 1826539) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags79Turbo_valid_B22_s_cert tags79Turbo_valid_B22_c_cert
    tags79TurboValidP_pos tags79TurboValidP_lt_pMax.le

theorem tags79Turbo_twoLevel_ratio_valid_B22_le {p : ℚ} (hp0 : 0 ≤ p)
    (hple : p ≤ tags79TurboValidPMax) :
    ((2 ^ 22 : ℕ) : ℚ) * p ≤ (13314 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 22)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 22) (r := 6) (sNum := 1826539) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags79Turbo_valid_B22_s_cert tags79Turbo_valid_B22_c_cert hp0 hple

set_option maxRecDepth 100000 in
/-- Bit-loss certificate for `tags-79-h256-turbo` at `B = 2^22`: `log₂(1.3314) < 0.413` bits. -/
theorem tags79Turbo_twoLevel_C_valid_B22_bits :
    ((13314 : ℚ) / 10000) ^ 1000 < 2 ^ 413 :=
  nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)

/-! #### 10b. `tags-87` and `tags-87-h256` (`N = 84, H = 9, g = 5`, `67.3193%` valid) at `B = 2^28, 2^24` -/

/-- Exact combinatorial valid-tuple per-challenge probability for `tags-87`. -/
def tags87ValidP : ℚ := (multiPins84ValidThetaNum tags87D87 : ℚ) / (secpQ : ℚ) ^ 9

/-- Exact combinatorial valid-tuple per-challenge probability for `tags-87-h256`. -/
def tags87H256ValidP : ℚ := (multiPins84ValidThetaNum tags87H256D : ℚ) / (secpQ : ℚ) ^ 9

/-- Compact rational upper bound on `tags87ValidP` / `tags87H256ValidP`:
`2409706 / (10^6 · 2^32) ≈ 5.61053 × 10⁻¹⁰`. -/
def tags87ValidPMax : ℚ := (2409706 : ℚ) / ((10 ^ 6 * 2 ^ 32 : ℕ) : ℚ)

def tags87H256ValidPMax : ℚ := tags87ValidPMax

theorem tags87H256ValidP_eq_tags87ValidP : tags87H256ValidP = tags87ValidP := by
  unfold tags87H256ValidP tags87ValidP
  rw [multiPins84ValidThetaNum_87H256_eq]

theorem tags87ValidP_pos : 0 < tags87ValidP := by
  unfold tags87ValidP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 9)

theorem tags87ValidP_lt_pMax : tags87ValidP < tags87ValidPMax := by
  unfold tags87ValidP tags87ValidPMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 9) (by decide +kernel) (by decide +kernel)

theorem tags87H256ValidP_pos : 0 < tags87H256ValidP := by
  rw [tags87H256ValidP_eq_tags87ValidP]; exact tags87ValidP_pos

theorem tags87H256ValidP_lt_pMax : tags87H256ValidP < tags87H256ValidPMax := by
  rw [tags87H256ValidP_eq_tags87ValidP]; exact tags87ValidP_lt_pMax

private theorem tags87_valid_B28_s_cert :
    1162538 * (10 ^ 6 * 2 ^ 32) ^ 4
      ≤ 10 ^ 6 * binomSumNum (2 ^ 28) 4 2409706 (10 ^ 6 * 2 ^ 32) := by
  decide +kernel

private theorem tags87_valid_B28_c_cert :
    2 ^ 28 * 2409706 * 1162538 ^ 1 * 10000 + 10772 * (10 ^ 6 * 2 ^ 32) * (10 ^ 6) ^ 1
      < 10772 * (10 ^ 6 * 2 ^ 32) * 1162538 ^ 1 := by
  decide +kernel

private theorem tags87_valid_B24_s_cert :
    10094573 * (10 ^ 6 * 2 ^ 32) ^ 3
      ≤ 10 ^ 7 * binomSumNum (2 ^ 24) 3 2409706 (10 ^ 6 * 2 ^ 32) := by
  decide +kernel

private theorem tags87_valid_B24_c_cert :
    2 ^ 24 * 2409706 * 10094573 ^ 1 * 10000 + 10048 * (10 ^ 6 * 2 ^ 32) * (10 ^ 7) ^ 1
      < 10048 * (10 ^ 6 * 2 ^ 32) * 10094573 ^ 1 := by
  decide +kernel

/-- **Tightened `C_K` certificate for `tags-87` at `B = 2^28`:**
`C_K < 1.0772` (`< 0.108` bits, down from `< 0.160` bits). -/
theorem tags87_twoLevel_C_valid_B28_lt :
    epochRatio (2 ^ 28) tags87ValidP < 10772 / 10000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 28) (r := 4) (sNum := 1162538) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags87_valid_B28_s_cert tags87_valid_B28_c_cert
    tags87ValidP_pos tags87ValidP_lt_pMax.le

theorem tags87_twoLevel_ratio_valid_B28_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags87ValidPMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (10772 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 28) (r := 4) (sNum := 1162538) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags87_valid_B28_s_cert tags87_valid_B28_c_cert hp0 hple

theorem tags87_twoLevel_C_valid_B28_bits :
    ((10772 : ℚ) / 10000) ^ 1000 < 2 ^ 108 :=
  tags79Turbo_twoLevel_C_valid_B20_bits

/-- **Tightened `C_K` certificate for `tags-87` at `B = 2^24`:**
`C_K < 1.0048` (`< 0.007` bits, down from `< 0.011` bits). -/
theorem tags87_twoLevel_C_valid_B24_lt :
    epochRatio (2 ^ 24) tags87ValidP < 10048 / 10000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 24) (r := 3) (sNum := 10094573) (sDen := 10 ^ 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags87_valid_B24_s_cert tags87_valid_B24_c_cert
    tags87ValidP_pos tags87ValidP_lt_pMax.le

theorem tags87_twoLevel_ratio_valid_B24_le {p : ℚ} (hp0 : 0 ≤ p) (hple : p ≤ tags87ValidPMax) :
    ((2 ^ 24 : ℕ) : ℚ) * p ≤ (10048 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 24)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 24) (r := 3) (sNum := 10094573) (sDen := 10 ^ 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags87_valid_B24_s_cert tags87_valid_B24_c_cert hp0 hple

set_option maxRecDepth 100000 in
/-- Bit-loss certificate for `tags-87` / `tags-87-h256` at `B = 2^24`:
`log₂(1.0048) < 0.007` bits. -/
theorem tags87_twoLevel_C_valid_B24_bits :
    ((10048 : ℚ) / 10000) ^ 1000 < 2 ^ 7 :=
  nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)

/-- **Tightened `C_K` certificate for `tags-87-h256` at `B = 2^28`:**
`C_K < 1.0772` (`< 0.108` bits). -/
theorem tags87H256_twoLevel_C_valid_B28_lt :
    epochRatio (2 ^ 28) tags87H256ValidP < 10772 / 10000 := by
  rw [tags87H256ValidP_eq_tags87ValidP]; exact tags87_twoLevel_C_valid_B28_lt

theorem tags87H256_twoLevel_ratio_valid_B28_le {p : ℚ} (hp0 : 0 ≤ p)
    (hple : p ≤ tags87H256ValidPMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (10772 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  tags87_twoLevel_ratio_valid_B28_le hp0 hple

theorem tags87H256_twoLevel_C_valid_B28_bits :
    ((10772 : ℚ) / 10000) ^ 1000 < 2 ^ 108 :=
  tags87_twoLevel_C_valid_B28_bits

/-- **Tightened `C_K` certificate for `tags-87-h256` at `B = 2^24`:**
`C_K < 1.0048` (`< 0.007` bits). -/
theorem tags87H256_twoLevel_C_valid_B24_lt :
    epochRatio (2 ^ 24) tags87H256ValidP < 10048 / 10000 := by
  rw [tags87H256ValidP_eq_tags87ValidP]; exact tags87_twoLevel_C_valid_B24_lt

theorem tags87H256_twoLevel_ratio_valid_B24_le {p : ℚ} (hp0 : 0 ≤ p)
    (hple : p ≤ tags87H256ValidPMax) :
    ((2 ^ 24 : ℕ) : ℚ) * p ≤ (10048 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 24)) :=
  tags87_twoLevel_ratio_valid_B24_le hp0 hple

theorem tags87H256_twoLevel_C_valid_B24_bits :
    ((10048 : ℚ) / 10000) ^ 1000 < 2 ^ 7 :=
  tags87_twoLevel_C_valid_B24_bits

/-! #### 10c. `tags-80-v2` (`DualBank114`, `86.6682%` valid excluding `valid_73`) at `B = 2^24, 2^28` -/

/-- Exact combinatorial valid-tuple per-challenge probability for `tags-80-v2` (excluding
all-shared `valid_73`). -/
def tags80V2ValidP : ℚ := (dualBank114ValidThetaNum tagsV2D80 : ℚ) / (secpQ : ℚ) ^ 8

/-- Compact rational upper bound on `tags80V2ValidP`:
`1308177 / (10^4 · 2^32) ≈ 3.04584 × 10⁻⁸`. -/
def tags80V2ValidPMax : ℚ := (1308177 : ℚ) / ((10 ^ 4 * 2 ^ 32 : ℕ) : ℚ)

theorem tags80V2ValidP_pos : 0 < tags80V2ValidP := by
  unfold tags80V2ValidP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 8)

theorem tags80V2ValidP_lt_pMax : tags80V2ValidP < tags80V2ValidPMax := by
  unfold tags80V2ValidP tags80V2ValidPMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 8) (by decide +kernel) (by decide +kernel)

private theorem tags80V2_valid_B24_s_cert :
    1666966 * (10 ^ 4 * 2 ^ 32) ^ 6
      ≤ 10 ^ 6 * binomSumNum (2 ^ 24) 6 1308177 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags80V2_valid_B24_c_cert :
    2 ^ 24 * 1308177 * 1666966 ^ 1 * 10000 + 12772 * (10 ^ 4 * 2 ^ 32) * (10 ^ 6) ^ 1
      < 12772 * (10 ^ 4 * 2 ^ 32) * 1666966 ^ 1 := by
  decide +kernel

private theorem tags80V2_valid_B28_s_cert :
    27769 * (10 ^ 4 * 2 ^ 32) ^ 5
      ≤ 10 ^ 4 * binomSumNum (2 ^ 25) 5 1308177 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags80V2_valid_B28_c_cert :
    2 ^ 28 * 1308177 * 27769 ^ 8 * 1000 + 8179 * (10 ^ 4 * 2 ^ 32) * (10 ^ 4) ^ 8
      < 8179 * (10 ^ 4 * 2 ^ 32) * 27769 ^ 8 := by
  decide +kernel

/-- **Tightened `C_K` certificate for `tags-80-v2` at `B = 2^24`:**
`C_K < 1.2772` (`< 0.353` bits `< 0.354` bits, down from `< 0.405` bits). -/
theorem tags80V2_twoLevel_C_valid_B24_lt :
    epochRatio (2 ^ 24) tags80V2ValidP < 12772 / 10000 :=
  epochRatio_lt_of_cert (m := 1) (q := 2 ^ 24) (r := 6) (sNum := 1666966) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags80V2_valid_B24_s_cert tags80V2_valid_B24_c_cert
    tags80V2ValidP_pos tags80V2ValidP_lt_pMax.le

theorem tags80V2_twoLevel_ratio_valid_B24_le {p : ℚ} (hp0 : 0 ≤ p)
    (hple : p ≤ tags80V2ValidPMax) :
    ((2 ^ 24 : ℕ) : ℚ) * p ≤ (12772 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 24)) :=
  epoch_ratio_le_of_cert (m := 1) (q := 2 ^ 24) (r := 6) (sNum := 1666966) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags80V2_valid_B24_s_cert tags80V2_valid_B24_c_cert hp0 hple

set_option maxRecDepth 100000 in
/-- Bit-loss certificate for `tags-80-v2` at `B = 2^24`:
`log₂(1.2772) < 0.353` bits (`< 0.354` bits). -/
theorem tags80V2_twoLevel_C_valid_B24_bits :
    ((12772 : ℚ) / 10000) ^ 1000 < 2 ^ 353
    ∧ ((12772 : ℚ) / 10000) ^ 1000 < 2 ^ 354 :=
  ⟨nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel),
   nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)⟩

/-- **Tightened `C_K` certificate for `tags-80-v2` at `B = 2^28`:**
`C_K < 8.179` (`< 3.032` bits, down from `< 3.238` bits). -/
theorem tags80V2_twoLevel_C_valid_B28_lt :
    epochRatio (2 ^ 28) tags80V2ValidP < 8179 / 1000 :=
  epochRatio_lt_of_cert (m := 8) (q := 2 ^ 25) (r := 5) (sNum := 27769) (sDen := 10 ^ 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags80V2_valid_B28_s_cert tags80V2_valid_B28_c_cert
    tags80V2ValidP_pos tags80V2ValidP_lt_pMax.le

theorem tags80V2_twoLevel_ratio_valid_B28_le {p : ℚ} (hp0 : 0 ≤ p)
    (hple : p ≤ tags80V2ValidPMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (8179 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  epoch_ratio_le_of_cert (m := 8) (q := 2 ^ 25) (r := 5) (sNum := 27769) (sDen := 10 ^ 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags80V2_valid_B28_s_cert tags80V2_valid_B28_c_cert hp0 hple

set_option maxRecDepth 100000 in
/-- Bit-loss certificate for `tags-80-v2` at `B = 2^28`: `log₂(8.179) < 3.032` bits. -/
theorem tags80V2_twoLevel_C_valid_B28_bits :
    ((8179 : ℚ) / 1000) ^ 1000 < 2 ^ 3032 :=
  nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)

/-! #### 10d. `tags-80` (`AllBlCllllf`, `50.9826%` valid) at `B = 2^28, 2^30, 2^32` -/

/-- Exact combinatorial valid-tuple per-challenge probability for `tags-80`. -/
def tags80ValidP : ℚ := (tag113ValidThetaNum pptD80 : ℚ) / (secpQ : ℚ) ^ 8

/-- Compact rational upper bound on `tags80ValidP`:
`362190 / (10^4 · 2^32) ≈ 8.43289 × 10⁻⁹`. -/
def tags80ValidPMax : ℚ := (362190 : ℚ) / ((10 ^ 4 * 2 ^ 32 : ℕ) : ℚ)

theorem tags80ValidP_pos : 0 < tags80ValidP := by
  unfold tags80ValidP
  exact div_pos (Nat.cast_pos.mpr (by decide +kernel)) (pow_pos (Nat.cast_pos.mpr secpQ_pos) 8)

theorem tags80ValidP_lt_pMax : tags80ValidP < tags80ValidPMax := by
  unfold tags80ValidP tags80ValidPMax
  rw [← Nat.cast_pow]
  exact rat_div_lt_div_of_nat (pow_pos secpQ_pos 8) (by decide +kernel) (by decide +kernel)

private theorem tags80_valid_B28_s_cert :
    3101293 * (10 ^ 4 * 2 ^ 32) ^ 7
      ≤ 10 ^ 6 * binomSumNum (2 ^ 27) 7 362190 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags80_valid_B28_c_cert :
    2 ^ 28 * 362190 * 3101293 ^ 2 * 10000 + 25264 * (10 ^ 4 * 2 ^ 32) * (10 ^ 6) ^ 2
      < 25264 * (10 ^ 4 * 2 ^ 32) * 3101293 ^ 2 := by
  decide +kernel

private theorem tags80_valid_B30_s_cert :
    30979 * (10 ^ 4 * 2 ^ 32) ^ 5
      ≤ 10 ^ 4 * binomSumNum (2 ^ 27) 5 362190 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags80_valid_B30_c_cert :
    2 ^ 30 * 362190 * 30979 ^ 8 * 1000 + 9056 * (10 ^ 4 * 2 ^ 32) * (10 ^ 4) ^ 8
      < 9056 * (10 ^ 4 * 2 ^ 32) * 30979 ^ 8 := by
  decide +kernel

private theorem tags80_valid_B32_s_cert :
    5825 * (10 ^ 4 * 2 ^ 32) ^ 2
      ≤ 10 ^ 3 * binomSumNum (2 ^ 28) 2 362190 (10 ^ 4 * 2 ^ 32) := by
  decide +kernel

private theorem tags80_valid_B32_c_cert :
    2 ^ 32 * 362190 * 5825 ^ 16 * 100 + 3622 * (10 ^ 4 * 2 ^ 32) * (10 ^ 3) ^ 16
      < 3622 * (10 ^ 4 * 2 ^ 32) * 5825 ^ 16 := by
  decide +kernel

/-- **Tightened `C_K` certificate for `tags-80` at `B = 2^28`:**
`C_K < 2.5264` (`< 1.338` bits, saving `0.831` bits vs raw `< 2.169` bits!). -/
theorem tags80_twoLevel_C_valid_B28_lt :
    epochRatio (2 ^ 28) tags80ValidP < 25264 / 10000 :=
  epochRatio_lt_of_cert (m := 2) (q := 2 ^ 27) (r := 7) (sNum := 3101293) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags80_valid_B28_s_cert tags80_valid_B28_c_cert
    tags80ValidP_pos tags80ValidP_lt_pMax.le

theorem tags80_twoLevel_ratio_valid_B28_le {p : ℚ} (hp0 : 0 ≤ p)
    (hple : p ≤ tags80ValidPMax) :
    ((2 ^ 28 : ℕ) : ℚ) * p ≤ (25264 / 10000 : ℚ) * (1 - (1 - p) ^ (2 ^ 28)) :=
  epoch_ratio_le_of_cert (m := 2) (q := 2 ^ 27) (r := 7) (sNum := 3101293) (sDen := 10 ^ 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags80_valid_B28_s_cert tags80_valid_B28_c_cert hp0 hple

set_option maxRecDepth 100000 in
/-- Bit-loss certificate for `tags-80` at `B = 2^28`: `log₂(2.5264) < 1.338` bits. -/
theorem tags80_twoLevel_C_valid_B28_bits :
    ((25264 : ℚ) / 10000) ^ 1000 < 2 ^ 1338 :=
  nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)

/-- **Tightened `C_K` certificate for `tags-80` at `B = 2^30`:**
`C_K < 9.056` (`< 3.179` bits, down from `< 4.151` bits). -/
theorem tags80_twoLevel_C_valid_B30_lt :
    epochRatio (2 ^ 30) tags80ValidP < 9056 / 1000 :=
  epochRatio_lt_of_cert (m := 8) (q := 2 ^ 27) (r := 5) (sNum := 30979) (sDen := 10 ^ 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags80_valid_B30_s_cert tags80_valid_B30_c_cert
    tags80ValidP_pos tags80ValidP_lt_pMax.le

theorem tags80_twoLevel_ratio_valid_B30_le {p : ℚ} (hp0 : 0 ≤ p)
    (hple : p ≤ tags80ValidPMax) :
    ((2 ^ 30 : ℕ) : ℚ) * p ≤ (9056 / 1000 : ℚ) * (1 - (1 - p) ^ (2 ^ 30)) :=
  epoch_ratio_le_of_cert (m := 8) (q := 2 ^ 27) (r := 5) (sNum := 30979) (sDen := 10 ^ 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags80_valid_B30_s_cert tags80_valid_B30_c_cert hp0 hple

set_option maxRecDepth 100000 in
/-- Bit-loss certificate for `tags-80` at `B = 2^30`: `log₂(9.056) < 3.179` bits. -/
theorem tags80_twoLevel_C_valid_B30_bits :
    ((9056 : ℚ) / 1000) ^ 1000 < 2 ^ 3179 :=
  nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)

/-- **Tightened `C_K` certificate for `tags-80` at `B = 2^32`:**
`C_K < 36.22` (`< 5.179` bits, down from `< 6.151` bits). -/
theorem tags80_twoLevel_C_valid_B32_lt :
    epochRatio (2 ^ 32) tags80ValidP < 3622 / 100 :=
  epochRatio_lt_of_cert (m := 16) (q := 2 ^ 28) (r := 2) (sNum := 5825) (sDen := 10 ^ 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tags80_valid_B32_s_cert tags80_valid_B32_c_cert
    tags80ValidP_pos tags80ValidP_lt_pMax.le

theorem tags80_twoLevel_ratio_valid_B32_le {p : ℚ} (hp0 : 0 ≤ p)
    (hple : p ≤ tags80ValidPMax) :
    ((2 ^ 32 : ℕ) : ℚ) * p ≤ (3622 / 100 : ℚ) * (1 - (1 - p) ^ (2 ^ 32)) :=
  epoch_ratio_le_of_cert (m := 16) (q := 2 ^ 28) (r := 2) (sNum := 5825) (sDen := 10 ^ 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tags80_valid_B32_s_cert tags80_valid_B32_c_cert hp0 hple

set_option maxRecDepth 100000 in
/-- Bit-loss certificate for `tags-80` at `B = 2^32`: `log₂(36.22) < 5.179` bits. -/
theorem tags80_twoLevel_C_valid_B32_bits :
    ((3622 : ℚ) / 100) ^ 1000 < 2 ^ 5179 :=
  nat_ratio_pow_lt_two_pow (by decide +kernel) (by decide +kernel)

end PQSB
