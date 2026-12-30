import Introspection.Script.TwoLevel.Interface
import Introspection.Script.TwoLevel.Ratio
import Introspection.Script.TwoLevel.Step2
import Introspection.Script.TwoLevel.Main
import Introspection.Script.Queries
import Introspection.Malleable.CommitRevealExample

/-! Workstream W2: Two-cell sanity arithmetic (`ToyTwoCellsStmt`), a non-vacuous two-message
    two-level construction over `Malleable.CommitReveal` with a release-making adversary
    satisfying `0 < toyAdv ≤ toyBound < 1` (`ToyNonVacuousStmt`), and an explicit
    single-accepting-cell row witnessing sharpness of the `4/3` epoch density ratio. -/
namespace Introspection.Script.TwoLevel.Toy
open OracleComp OracleSpec Malleable Introspection.Script Introspection.Script.TwoLevel
open scoped ENNReal

/-! ## 1. Exact Two-Cell Sanity Arithmetic (`p = 1/2`, `B = 2`) -/

def toyEpochSuccess : ℚ := 1 - (1 - 1 / 2) ^ 2
def toyTimeout : ℚ := (1 - 1 / 2) ^ 2
def toyExpectedTests : ℚ := ∑ i ∈ Finset.range 2, (1 - 1 / 2 : ℚ) ^ i

/-- **Workstream W2**: `ToyTwoCellsStmt` (`3/4`, `1/4`, `3/2`, and `ratioOK 2 (1/2) (4/3)`). -/
theorem toy_two_cells : ToyTwoCellsStmt toyEpochSuccess toyTimeout toyExpectedTests := by
  unfold ToyTwoCellsStmt toyEpochSuccess toyTimeout toyExpectedTests ratioOK
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  simp [Finset.sum_range_succ]
  norm_num

/-! ## 2. Reusable `ENNReal` and `Bool` Helpers -/

theorem prEvent_bool_true : Pr{let w ← $ᵗ Bool}[w = true] = (2 : ℝ≥0∞)⁻¹ := by
  have h := SampleableType.prEvent_uniformSample_eq_singleton true
  rw [Fintype.card_bool] at h
  exact h

theorem prEvent_bool_false : Pr{let w ← $ᵗ Bool}[w = false] = (2 : ℝ≥0∞)⁻¹ := by
  have h := SampleableType.prEvent_uniformSample_eq_singleton false
  rw [Fintype.card_bool] at h
  exact h

theorem ennreal_one_sub_half_sq :
    (1 : ℝ≥0∞) - (1 - (2 : ℝ≥0∞)⁻¹) ^ 2 = (3 : ℝ≥0∞) / 4 := by
  have hhalf_le : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one]
    exact one_le_two
  rw [ennreal_one_sub_one_sub_pow_eq 2 hhalf_le]
  have htoR : ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_inv]; norm_num
  rw [htoR]
  have hnum : (1 : ℝ) - (1 - 1 / 2) ^ 2 = 3 / 4 := by norm_num
  rw [hnum, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem ennreal_four_thirds_mul_three_quarters :
    ((4 : ℝ≥0∞) / 3) * ((3 : ℝ≥0∞) / 4) = 1 := by
  simp only [div_eq_mul_inv]
  rw [mul_assoc, ← mul_assoc (3 : ℝ≥0∞)⁻¹ 3,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Uniform random table `M × R → W` using the exact `SampleableType` instance synthesized
    polymorphically inside `advWith`, `botReduction`, and `prEvent_uniformTable_update`. -/
noncomputable def sampleTable (M R W : Type) [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    [SampleableType W] : ProbComp (M × R → W) :=
  $ᵗ (M × R → W)

/-- Uniform vector `Fin E → A` using the exact `SampleableType` instance synthesized
    polymorphically inside `twoLevelSigner`. -/
noncomputable def sampleFinVec (E : Nat) (A : Type) [SampleableType A] : ProbComp (Fin E → A) :=
  $ᵗ (Fin E → A)

theorem prEvent_uniformTable_bool_true {M R : Type} [Fintype M] [Fintype R]
    [DecidableEq M] [DecidableEq R] (l : M × R) :
    prEvent (do let chal ← sampleTable M R Bool; pure (chal l = true)) = (2 : ℝ≥0∞)⁻¹ := by
  unfold sampleTable
  have h : Pr{let chal ← $ᵗ (M × R → Bool)}[chal l = true] = (2 : ℝ≥0∞)⁻¹ := by
    rw [prEvent_uniformTable_update (R := fun _ => Bool) l]
    simp only [Function.update_self]
    rw [pr_swap, OracleComp.prEvent_bind_const, prEvent_bool_true]
  simpa only [prEvent_norm] using h

theorem prEvent_uniform_ge {α : Type} [SampleableType α] (f : α → ProbComp Prop) (c : ℝ≥0∞)
    (h : ∀ a, c ≤ prEvent (f a)) : c ≤ prEvent (($ᵗ α : ProbComp α) >>= f) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete]
  calc c = c * 𝒟[($ᵗ α : ProbComp α)] Set.univ := by simp
    _ = ∫⁻ _a, c ∂𝒟[($ᵗ α : ProbComp α)] := (MeasureTheory.lintegral_const c).symm
    _ ≤ ∫⁻ a, prEvent (f a) ∂𝒟[($ᵗ α : ProbComp α)] := MeasureTheory.lintegral_mono h

/-- Full 2-cell index embedding `Fin 2 ↪ Bool`. -/
def boolIdx : Fin 2 ↪ Bool where
  toFun i := decide (i.val = 1)
  inj' i j h := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Single 2-cell epoch schedule over `L = Bool`. -/
def toySched : EpochSchedule Bool 1 :=
  EpochSchedule.uniform boolIdx 1

/-- XOR on `Bool` is a mask action. -/
theorem toy_isMaskAction : IsMaskAction (xor : Bool → Bool → Bool) := by
  constructor
  · intro l
    refine ⟨fun a b h => ?_, fun y => ⟨xor l y, by cases l <;> cases y <;> rfl⟩⟩
    cases l <;> cases a <;> cases b <;> simp_all
  · intro μ
    refine ⟨fun a b h => ?_, fun y => ⟨xor y μ, by cases μ <;> cases y <;> rfl⟩⟩
    cases μ <;> cases a <;> cases b <;> simp_all

/-! ## 3. Parameterized Two-Message Construction over `Malleable.CommitReveal` -/

section Parameterized

variable (N : Type) [Fintype N] [DecidableEq N] [SampleableType N]

/-- Base `CommitReveal` scheme: 1 commitment entry (`Fin 1`), 1 component (`t = 1`),
    secrets and hash outputs in `N`. -/
noncomputable def toyBaseOf :
    Malleable.Scheme N N ((Fin 1 → N) × (Fin 1 → N)) (Fin 1 → N) (Fin 1) N 1 :=
  CommitReveal.scheme
    (CommitReveal.uniformSecrets (fun _ : Fin 1 => (id : N → N)))
    (fun _ _ _ => true) (fun _ => true) Nat.one_pos

/-- Concrete two-level toy construction over `N`:
    - Challenge space `W = Bool`, accepting exactly `w = true` (`p = α = 1/2`).
    - Payload `G = N` carrying the opening `k.1 0` of entry `0`. -/
noncomputable def toyCOf :
    Construction N N ((Fin 1 → N) × (Fin 1 → N)) (Fin 1 → N) (Fin 1) N 1 Bool N where
  base := toyBaseOf N
  search := fun _ k w => if w then some (k.1 0) else none
  baseOf := fun g => (fun _ => 0, fun _ => g)
  check := fun _ w _ => w
  search_sign := by
    intro H k w g h
    cases w with
    | false => simp at h
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      funext i
      rfl

/-- Search simulator: requests component `0` for entry `0`, outputs `(opening, true)`. -/
def toySimOf : Simulator N N (Fin 1 → N) (Fin 1) N 1 N Bool :=
  fun _ => pure (.request 0 0 fun s => .done (s, true))

omit [Fintype N] in
/-- Exact per-challenge success probability `p = 1/2` for every `(H, k)`. -/
theorem toyOf_successProb (H : N → N) (k : (Fin 1 → N) × (Fin 1 → N)) :
    successProb (toyCOf N) H k = (2 : ℝ≥0∞)⁻¹ := by
  unfold successProb
  have hiff : ∀ w : Bool, ((toyCOf N).search H k w).isSome = true ↔ w = true := by
    intro w; cases w <;> simp [toyCOf]
  simp_rw [hiff]
  exact prEvent_bool_true

omit [Fintype N] in
/-- `ForgerBoundOnKeygen` holds with `α = 1/2`. -/
theorem toyOf_forgerBound : ForgerBoundOnKeygen (toyCOf N) (2 : ℝ≥0∞)⁻¹ := by
  intro H k _ g₀ _
  rw [← prEvent_bool_true]
  refine prEvent_mono _ _ _ fun w hw => ?_
  obtain ⟨_, hc, -, -⟩ := hw
  exact hc

omit [Fintype N] in
/-- `SimulatableOnKeygen` holds with `Γ = 1`. -/
theorem toyOf_simulatable : SimulatableOnKeygen (toyCOf N) (toySimOf N) 1 := by
  classical
  refine ⟨?_, ?_⟩
  · intro H k _ s hs
    simp only [toySimOf, support_pure, Set.mem_singleton_iff] at hs
    subst hs
    refine ⟨k.1 0, true, ?_⟩
    simp only [SimTree.run, Requests.empty, toyCOf, toyBaseOf, CommitReveal.scheme,
      Option.isNone_none, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [Construction.full]
  · intro H k _ E
    have hout : (toyCOf N).simOut H k (.request 0 0 fun s => .done (s, true)) = some (k.1 0, true) := by
      simp [Construction.simOut, SimTree.run, Requests.empty, toyCOf, toyBaseOf, CommitReveal.scheme]
    by_cases hE : (k.1 0, true) ∈ E
    · have hs : Pr{let s ← toySimOf N ((toyCOf N).base.pk k)}[
          ∃ o ∈ (toyCOf N).simOut H k s, o ∈ E] = 1 := by
        simp only [toySimOf, map_pure, prEvent_pure_prop, hout]
        simp [hE]
      rw [hs, one_mul, mul_one]
      unfold successProb
      refine prEvent_mono _ _ _ fun w hw => ?_
      obtain ⟨g, hg, -⟩ := hw
      rw [hg]
      rfl
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun w hw => hE ?_) zero_le
      obtain ⟨g, hg, hm⟩ := hw
      cases w with
      | false => simp [toyCOf] at hg
      | true =>
        simp only [toyCOf, ↓reduceIte, Option.some.injEq] at hg
        subst hg
        exact hm

omit [Fintype N] in
/-- `EpochRatioBound` holds at `B = 2` with `C = 4/3`. -/
theorem toyOf_epochRatioBound : EpochRatioBound (toyCOf N) 2 ((4 : ℝ≥0∞) / 3) := by
  intro H k _
  unfold ratioOKENN
  rw [toyOf_successProb, ennreal_one_sub_half_sq, ennreal_four_thirds_mul_three_quarters]
  simp only [Nat.cast_ofNat]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

omit [Fintype N] [DecidableEq N] [SampleableType N] in
/-- `SimBudget (toySimOf N) 0`. -/
theorem toyOf_simBudget : SimBudget (toySimOf N) 0 := by
  intro p s hs
  simp only [toySimOf, support_pure, Set.mem_singleton_iff] at hs
  subst hs
  exact .request 0 0 _ 0 fun _ => .done _ 0

/-- Explicit release-making adversary on two messages (`M = Bool`):
    requests a signature on `false`, then outputs the released base signature on `true`
    (or dummy `n₀` on timeout), making zero challenge or hash queries. -/
def toyTreeOf (n₀ : N) : Tree N N Bool (Bool × Bool) Bool N :=
  .done (.request false fun
    | some (_, g) => .done (true, (false, false), g)
    | none => .done (true, (false, false), n₀))

def toyAdvOf (n₀ : N) : Adversary N N (Fin 1 → N) Bool (Bool × Bool) Bool N :=
  fun _ => pure (toyTreeOf N n₀)

omit [Fintype N] [DecidableEq N] [SampleableType N] in
theorem toyAdvOf_chalBudget (n₀ : N) : ChalBudget (toyAdvOf N n₀) 0 := by
  intro p a ha
  simp only [toyAdvOf, support_pure, Set.mem_singleton_iff] at ha
  subst ha
  refine .done _ 0 fun r => ?_
  cases r with
  | none => exact .done _ 0 trivial
  | some _ => exact .done _ 0 trivial

omit [Fintype N] [DecidableEq N] [SampleableType N] in
theorem toyAdvOf_hashBudget (n₀ : N) : HashBudget (toyAdvOf N n₀) 0 := by
  intro p a ha
  simp only [toyAdvOf, support_pure, Set.mem_singleton_iff] at ha
  subst ha
  refine .done _ 0 fun r => ?_
  cases r with
  | none => exact .done _ 0 trivial
  | some _ => exact .done _ 0 trivial

/-- Lower bound: `3/8 ≤ advWith ... (toyAdvOf N n₀)` (from the release branch). -/
theorem toyAdvOf_ge (n₀ : N) :
    (3 : ℝ≥0∞) / 8 ≤
      advWith (toyCOf N) changedMessageRule (twoLevelSigner (toyCOf N) xor toySched)
        (toyAdvOf N n₀) := by
  let outOf : Option ((Bool × Bool) × N) → Bool × (Bool × Bool) × N
    | some (_, g) => (true, (false, false), g)
    | none => (true, (false, false), n₀)
  have hrew :
      advWith (toyCOf N) changedMessageRule (twoLevelSigner (toyCOf N) xor toySched)
        (toyAdvOf N n₀) =
      prEvent (do
        let H ← $ᵗ (N → N)
        let x ← $ᵗ (Fin 1 → N)
        let ss ← sampleFinVec 1 Bool
        let μs ← sampleFinVec 1 Bool
        let chal ← sampleTable Bool (Bool × Bool) Bool
        let k := (x, fun e => H (x e))
        let rep := signTwoLevel (toyCOf N) xor toySched H chal k false ss μs
        let out := outOf rep
        pure (changedMessageRule false rep out ∧
          (toyCOf N).verify H chal ((toyCOf N).base.pk k) out.1 out.2.1 out.2.2 = true)) := by
    unfold advWith sampleTable sampleFinVec
    refine prEvent_bind_congr' ($ᵗ (N → N)) _ _ fun H => ?_
    have hkg : (toyCOf N).base.keygen H =
        (do let x ← $ᵗ (Fin 1 → N); pure (x, fun e => H (x e))) := by
      simp [toyCOf, toyBaseOf, CommitReveal.scheme, CommitReveal.uniformSecrets,
        map_eq_bind_pure_comp]
    rw [hkg]
    simp only [bind_assoc, pure_bind]
    rw [prEvent_swap _ ($ᵗ (Fin 1 → N))]
    refine prEvent_bind_congr' ($ᵗ (Fin 1 → N)) _ _ fun x => ?_
    have hrun : ∀ (chal : Bool × (Bool × Bool) → Bool) (rep : Option ((Bool × Bool) × N)),
        (match rep with
          | some (_, g) => (Strategy.done (true, (false, false), g) :
              Strategy N N (Bool × (Bool × Bool)) Bool (Bool × (Bool × Bool) × N))
          | none => Strategy.done (true, (false, false), n₀)).run H chal = outOf rep := by
      intro chal rep; cases rep <;> rfl
    simp only [toyAdvOf, pure_bind, winProbWith, toyTreeOf, Strategy.run, twoLevelSigner,
      bind_assoc, hrun]
    rw [prEvent_swap]
    refine prEvent_bind_congr' _ _ _ fun ss => ?_
    exact prEvent_swap _ _ _
  rw [hrew]
  have hcell : ∀ (H : N → N) (x : Fin 1 → N) (ss μs : Fin 1 → Bool),
      (3 : ℝ≥0∞) / 8 ≤
        prEvent (do
          let chal ← sampleTable Bool (Bool × Bool) Bool
          let k := (x, fun e => H (x e))
          let rep := signTwoLevel (toyCOf N) xor toySched H chal k false ss μs
          let out := outOf rep
          pure (changedMessageRule false rep out ∧
            (toyCOf N).verify H chal ((toyCOf N).base.pk k) out.1 out.2.1 out.2.2 = true)) := by
    intro H x ss μs
    set k : (Fin 1 → N) × (Fin 1 → N) := (x, fun e => H (x e))
    set l₀ : Bool × (Bool × Bool) := (true, (false, false))
    set l₁ : Bool × (Bool × Bool) := (false, (ss 0, xor false (μs 0)))
    set l₂ : Bool × (Bool × Bool) := (false, (ss 0, xor true (μs 0)))
    have h01 : l₁ ≠ l₀ := by simp [l₀, l₁]
    have h02 : l₂ ≠ l₀ := by simp [l₀, l₂]
    have h12 : l₂ ≠ l₁ := by
      intro heq
      have hlt : xor true (μs 0) = xor false (μs 0) := by
        simpa [l₁, l₂] using congrArg (fun z => z.2.2) heq
      cases μs 0 <;> simp at hlt
    have hprob :
        prEvent (do
          let chal ← sampleTable Bool (Bool × Bool) Bool
          pure (chal l₀ = true ∧ (chal l₁ = true ∨ chal l₂ = true))) = (3 : ℝ≥0∞) / 8 := by
      have hgen : ∀ (D : Type) [Fintype D] [DecidableEq D] (a b c : D),
          b ≠ a → c ≠ a → c ≠ b →
          Pr{let chal ← $ᵗ (D → Bool)}[
            chal a = true ∧ (chal b = true ∨ chal c = true)] = (3 : ℝ≥0∞) / 8 := by
        intro D _ _ a b c hba hca hcb
        rw [prEvent_uniformTable_update (R := fun _ => Bool) a]
        have heq0 : ∀ (u₀ : Bool) (chal : D → Bool),
            (Function.update chal a u₀ a = true ∧
              (Function.update chal a u₀ b = true ∨ Function.update chal a u₀ c = true)) ↔
            (u₀ = true ∧ (chal b = true ∨ chal c = true)) := by
          intro u₀ chal
          simp [Function.update_of_ne hba, Function.update_of_ne hca]
        simp_rw [heq0]
        rw [prEvent_bind_bind_and, prEvent_bool_true]
        rw [prEvent_uniformTable_update (R := fun _ => Bool) b]
        have heq1 : ∀ (u₁ : Bool) (chal : D → Bool),
            (Function.update chal b u₁ b = true ∨ Function.update chal b u₁ c = true) ↔
            (u₁ = true ∨ chal c = true) := by
          intro u₁ chal
          simp [Function.update_of_ne hcb]
        simp_rw [heq1]
        have hor : Pr{let u₁ ← $ᵗ Bool; let chal ← $ᵗ (D → Bool)}[
            u₁ = true ∨ chal c = true] = 3 / 4 := by
          have hnot : Pr{let u₁ ← $ᵗ Bool; let chal ← $ᵗ (D → Bool)}[
              ¬ (u₁ = true ∨ chal c = true)] = (4 : ℝ≥0∞)⁻¹ := by
            simp only [not_or, Bool.not_eq_true]
            rw [prEvent_bind_bind_and, prEvent_bool_false]
            have hl2 : Pr{let chal ← $ᵗ (D → Bool)}[chal c = false] = (2 : ℝ≥0∞)⁻¹ := by
              rw [prEvent_uniformTable_update (R := fun _ => Bool) c]
              simp only [Function.update_self]
              rw [pr_swap, OracleComp.prEvent_bind_const, prEvent_bool_false]
            rw [hl2, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            norm_num
          have hsum :
              Pr{let u₁ ← $ᵗ Bool; let chal ← $ᵗ (D → Bool)}[
                u₁ = true ∨ chal c = true] +
              Pr{let u₁ ← $ᵗ Bool; let chal ← $ᵗ (D → Bool)}[
                ¬ (u₁ = true ∨ chal c = true)] = 1 := by
            have h := prEvent_add_prEvent_not_eq_prEvent_true
              (do let u₁ ← $ᵗ Bool; let chal ← $ᵗ (D → Bool); pure (u₁, chal) :
                ProbComp _)
              (fun z => z.1 = true ∨ z.2 c = true)
            have h1 : Pr{let _u₁ ← $ᵗ Bool; let _chal ← $ᵗ (D → Bool)}[True] = 1 := by
              simp
            simpa only [prEvent_norm, h1] using h
          rw [hnot] at hsum
          have hsub : (1 : ℝ≥0∞) - (4 : ℝ≥0∞)⁻¹ = 3 / 4 := by
            have h4 := ennreal_one_sub_half_sq
            have hsq : (1 - (2 : ℝ≥0∞)⁻¹) ^ 2 = (4 : ℝ≥0∞)⁻¹ := by
              have h1 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
                ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
              have hadd : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by rw [← two_mul, h1]
              rw [← hadd, ENNReal.add_sub_cancel_left (by simp), sq,
                ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
              norm_num
            rw [← hsq]; exact h4
          rw [← hsub, ← hsum, ENNReal.add_sub_cancel_right (by simp)]
        rw [hor, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹ 3, mul_assoc,
          ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      have hinst := hgen (Bool × (Bool × Bool)) l₀ l₁ l₂ h01 h02 h12
      unfold sampleTable
      simpa only [prEvent_norm] using hinst
    rw [← hprob]
    have hmono := prEvent_mono (sampleTable Bool (Bool × Bool) Bool)
      (fun chal => chal l₀ = true ∧ (chal l₁ = true ∨ chal l₂ = true))
      (fun chal =>
        let rep := signTwoLevel (toyCOf N) xor toySched H chal k false ss μs
        let out := outOf rep
        changedMessageRule false rep out ∧
          (toyCOf N).verify H chal ((toyCOf N).base.pk k) out.1 out.2.1 out.2.2 = true)
      (fun chal ⟨h0, h12'⟩ => by
        have hrep : ∃ ρ, signTwoLevel (toyCOf N) xor toySched H chal k false ss μs = some (ρ, k.1 0) := by
          unfold signTwoLevel EpochWin.pub idealEpochs evalEpochList toySched EpochSchedule.uniform
          simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.findSome?_cons]
          have hb0 : boolIdx 0 = false := rfl
          have hb1 : boolIdx 1 = true := rfl
          rcases h12' with h1' | h2'
          · simp only [l₁, Bool.false_xor] at h1'
            refine ⟨(ss 0, xor false (μs 0)), ?_⟩
            simp [toyCOf, hb0, h1']
          · cases hc1 : chal (false, (ss 0, μs 0)) with
            | true =>
              refine ⟨(ss 0, xor false (μs 0)), ?_⟩
              simp [toyCOf, hb0, hc1]
            | false =>
              simp only [l₂, Bool.true_xor] at h2'
              refine ⟨(ss 0, xor true (μs 0)), ?_⟩
              simp [toyCOf, hb0, hb1, hc1, h2']
        obtain ⟨ρ, hrep⟩ := hrep
        dsimp only
        rw [hrep]
        refine ⟨by simp [changedMessageRule, outOf], ?_⟩
        simp only [outOf, Construction.verify, Bool.and_eq_true, toyCOf, toyBaseOf,
          CommitReveal.scheme, Bool.true_and, decide_eq_true_eq]
        exact ⟨fun _ => rfl, h0⟩)
    simpa only [prEvent_norm] using hmono
  exact prEvent_uniform_ge _ _ fun H =>
    prEvent_uniform_ge _ _ fun x =>
      prEvent_uniform_ge _ _ fun ss =>
        prEvent_uniform_ge _ _ fun μs => hcell H x ss μs

/-- Theorem A instantiated directly on `(toyCOf N, xor, toySched, 2, toySimOf N, 1/2, 1, 4/3, 0, toyAdvOf N n₀)`,
    confirming that all hypotheses of `unforgeable_twoLevel` are simultaneously satisfied. -/
theorem toyAdvOf_le_bound (n₀ : N) :
    advWith (toyCOf N) changedMessageRule (twoLevelSigner (toyCOf N) xor toySched)
      (toyAdvOf N n₀) ≤
      ((4 : ℝ≥0∞) / 3) * 1 *
        Malleable.advantage (toyCOf N).base ((toyCOf N).simReduction (toySimOf N) (toyAdvOf N n₀)) +
      Malleable.advantage (toyCOf N).base ((toyCOf N).botReduction (toyAdvOf N n₀)) +
      saltError 0 1 (Fintype.card Bool) + (0 + 1) * (2 : ℝ≥0∞)⁻¹ :=
  unforgeable_twoLevel (toyCOf N) xor toySched 2 (toySimOf N) (2 : ℝ≥0∞)⁻¹ 1 ((4 : ℝ≥0∞) / 3) 0
    (toyAdvOf N n₀)
    toy_isMaskAction
    (fun _ => le_rfl)
    (toyOf_forgerBound N)
    (toyOf_simulatable N)
    (toyOf_epochRatioBound N)
    (toyAdvOf_chalBudget N n₀)

/-! ## 4. Explicit Single-Accepting-Cell Row Witnessing the `4/3` Density Ratio -/

/-- Event that a 2-cell row has precisely one accepting cell (`row false ≠ row true`). -/
def oneAcceptingCell (row : Bool → Bool) : Prop :=
  row false ≠ row true

omit [Fintype N] in
/-- On the 2-cell toy (`p = 1/2`, `B = 2`), the single-accepting-cell event achieves exact
    equality in `EpochJointDominatedStmt` at `C = 4/3`:
    `Pr_real = 1/2 = (4/3) * (3/4) * 1 * (1/2) = C * (1 - (1 - p)^2) * Γ * Pr_comp`. -/
theorem toyOf_density_ratio_sharp (H : N → N) (k : (Fin 1 → N) × (Fin 1 → N)) :
    Pr{let _s ← $ᵗ Bool; let μ ← $ᵗ Bool; let row ← $ᵗ (Bool → Bool)}[
      ∃ j lt g w, evalEpochList (toyCOf N) xor boolIdx H k μ row = some (j, lt, g, w) ∧
        oneAcceptingCell row] =
      ((4 : ℝ≥0∞) / 3) * (1 - (1 - successProb (toyCOf N) H k) ^ 2) * 1 *
        Pr{let _s ← $ᵗ Bool; let lt ← $ᵗ Bool; let row ← $ᵗ (Bool → Bool)
           let simT ← toySimOf N ((toyCOf N).base.pk k)}[
          ∃ o ∈ (toyCOf N).simOut H k simT, oneAcceptingCell (Function.update row lt o.2)] := by
  have hreal :
      Pr{let _s ← $ᵗ Bool; let μ ← $ᵗ Bool; let row ← $ᵗ (Bool → Bool)}[
        ∃ j lt g w, evalEpochList (toyCOf N) xor boolIdx H k μ row = some (j, lt, g, w) ∧
          oneAcceptingCell row] = (2 : ℝ≥0∞)⁻¹ := by
    have hiff : ∀ (μ : Bool) (row : Bool → Bool),
        (∃ j lt g w, evalEpochList (toyCOf N) xor boolIdx H k μ row = some (j, lt, g, w) ∧
          oneAcceptingCell row) ↔ row false ≠ row true := by
      intro μ row
      constructor
      · rintro ⟨_, _, _, _, _, hone⟩; exact hone
      · intro hone
        unfold evalEpochList
        simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.findSome?_cons]
        have hb0 : boolIdx 0 = false := rfl
        have hb1 : boolIdx 1 = true := rfl
        simp only [hb0]
        cases μ <;> cases hf : row false <;> cases ht : row true
        · exact absurd (hf.trans ht.symm) hone
        · exact ⟨1, true, k.1 0, true, by simp [toyCOf, hf, ht, hb1], hone⟩
        · exact ⟨0, false, k.1 0, true, by simp [toyCOf, hf], hone⟩
        · exact absurd (hf.trans ht.symm) hone
        · exact absurd (hf.trans ht.symm) hone
        · exact ⟨0, true, k.1 0, true, by simp [toyCOf, ht], hone⟩
        · exact ⟨1, false, k.1 0, true, by simp [toyCOf, hf, ht, hb1], hone⟩
        · exact absurd (hf.trans ht.symm) hone
    simp_rw [hiff]
    rw [OracleComp.prEvent_bind_const ($ᵗ Bool), OracleComp.prEvent_bind_const ($ᵗ Bool)]
    rw [prEvent_uniformTable_update (R := fun _ : Bool => Bool) false]
    have hupd : ∀ (u : Bool) (row : Bool → Bool),
        (Function.update row false u false ≠ Function.update row false u true) ↔ u ≠ row true := by
      intro u row; simp
    simp_rw [hupd]
    rw [pr_swap]
    have hfixed : ∀ row : Bool → Bool,
        Pr{let u ← $ᵗ Bool}[u ≠ row true] = (2 : ℝ≥0∞)⁻¹ := by
      intro row
      cases hrt : row true
      · have hne : ∀ u : Bool, (u ≠ false) ↔ u = true := by decide
        simp_rw [hne]; exact prEvent_bool_true
      · have hne : ∀ u : Bool, (u ≠ true) ↔ u = false := by decide
        simp_rw [hne]; exact prEvent_bool_false
    let : MeasurableSpace (Bool → Bool) := ⊤
    rw [prEvent_bind_of_discrete]
    simp_rw [hfixed]
    rw [MeasureTheory.lintegral_const]
    simp
  have hcomp :
      Pr{let s ← $ᵗ Bool; let lt ← $ᵗ Bool; let row ← $ᵗ (Bool → Bool)
         let simT ← toySimOf N ((toyCOf N).base.pk k)}[
        ∃ o ∈ (toyCOf N).simOut H k simT, oneAcceptingCell (Function.update row lt o.2)] =
      (2 : ℝ≥0∞)⁻¹ := by
    have hout : (toyCOf N).simOut H k (.request 0 0 fun s => .done (s, true)) = some (k.1 0, true) := by
      simp [Construction.simOut, SimTree.run, Requests.empty, toyCOf, toyBaseOf, CommitReveal.scheme]
    have hsim_eq : ∀ (lt : Bool) (row : Bool → Bool),
        (∃ o ∈ (toyCOf N).simOut H k (.request 0 0 fun s => .done (s, true)),
          oneAcceptingCell (Function.update row lt o.2)) ↔
        oneAcceptingCell (Function.update row lt true) := by
      intro lt row
      rw [hout]
      simp
    simp only [toySimOf, prEvent_norm, hsim_eq]
    rw [OracleComp.prEvent_bind_const ($ᵗ Bool)]
    have hlt : ∀ lt : Bool,
        Pr{let row ← $ᵗ (Bool → Bool)}[oneAcceptingCell (Function.update row lt true)] =
        (2 : ℝ≥0∞)⁻¹ := by
      intro lt
      cases lt
      · have hiff : ∀ row : Bool → Bool,
            oneAcceptingCell (Function.update row false true) ↔ row true = false := by
          intro row; simp [oneAcceptingCell]
        simp_rw [hiff]
        rw [prEvent_uniformTable_update (R := fun _ : Bool => Bool) true]
        simp only [Function.update_self]
        rw [pr_swap, OracleComp.prEvent_bind_const, prEvent_bool_false]
      · have hiff : ∀ row : Bool → Bool,
            oneAcceptingCell (Function.update row true true) ↔ row false = false := by
          intro row; simp [oneAcceptingCell]
        simp_rw [hiff]
        rw [prEvent_uniformTable_update (R := fun _ : Bool => Bool) false]
        simp only [Function.update_self]
        rw [pr_swap, OracleComp.prEvent_bind_const, prEvent_bool_false]
    let : MeasurableSpace Bool := ⊤
    rw [prEvent_bind_of_discrete]
    simp_rw [hlt]
    rw [MeasureTheory.lintegral_const]
    simp
  rw [hreal, hcomp, toyOf_successProb, ennreal_one_sub_half_sq, mul_one,
    ennreal_four_thirds_mul_three_quarters, one_mul]

end Parameterized

/-! ## 5. Concrete Numerical Instance (`N = Fin 64`) -/

noncomputable abbrev toyC := toyCOf (Fin 64)
abbrev toySim := toySimOf (Fin 64)
abbrev toyAdv := toyAdvOf (Fin 64) 0

/-- Real advantage of `toyAdv` in the two-level changed-message game (`N = Fin 64`). -/
noncomputable def toyAdvVal : ℝ≥0∞ :=
  advWith toyC changedMessageRule (twoLevelSigner toyC xor toySched) toyAdv

/-- Theorem A upper bound evaluated on `(toyC, toySim, toySched, toyAdv)`. -/
noncomputable def toyBoundVal : ℝ≥0∞ :=
  ((4 : ℝ≥0∞) / 3) * 1 * Malleable.advantage toyC.base (toyC.simReduction toySim toyAdv) +
    Malleable.advantage toyC.base (toyC.botReduction toyAdv) +
    saltError 0 1 (Fintype.card Bool) + (0 + 1) * (2 : ℝ≥0∞)⁻¹

/-- Numerical upper bound on `toyBoundVal`: `toyBoundVal ≤ 55 / 96 < 1`. -/
theorem toyBound_lt_one : toyBoundVal < 1 := by
  have hbase : ∀ (B_adv : Malleable.Adversary (Fin 64) (Fin 64) (Fin 1 → Fin 64) (Fin 1) (Fin 64) 1),
      (∀ p, ∀ b ∈ support (B_adv p), b.Within 0) →
      Malleable.advantage toyC.base B_adv ≤ (32 : ℝ≥0∞)⁻¹ := by
    intro B_adv hQ
    have h := CommitReveal.advantage_uniform_le_of_disjoint
      (V := Fin 64) (fun _ : Fin 1 => (id : Fin 64 → Fin 64))
      (fun _ => Function.injective_id)
      (fun e e' _ _ hne => absurd (Subsingleton.elim e e') hne)
      (fun _ _ _ => true) (fun _ => true) Nat.one_pos B_adv 0 hQ
    refine h.trans (le_of_eq ?_)
    simp only [Fintype.card_fin, Nat.cast_zero, zero_add, one_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [← two_mul, show (64 : ℝ≥0∞) = 2 * 32 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hB1 : Malleable.advantage toyC.base (toyC.simReduction toySim toyAdv) ≤ (32 : ℝ≥0∞)⁻¹ :=
    hbase _ (toyC.simReduction_within toySim toyAdv 0 0 (toyAdvOf_hashBudget (Fin 64) 0)
      (toyOf_simBudget (Fin 64)))
  have hB2 : Malleable.advantage toyC.base (toyC.botReduction toyAdv) ≤ (32 : ℝ≥0∞)⁻¹ :=
    hbase _ (toyC.botReduction_within toyAdv 0 (toyAdvOf_hashBudget (Fin 64) 0))
  have hsalt : saltError 0 1 (Fintype.card Bool) = 0 := by
    simp [saltError]
  have hle : toyBoundVal ≤ (55 : ℝ≥0∞) / 96 := by
    unfold toyBoundVal
    rw [hsalt]
    calc
      ((4 : ℝ≥0∞) / 3) * 1 * Malleable.advantage toyC.base (toyC.simReduction toySim toyAdv) +
          Malleable.advantage toyC.base (toyC.botReduction toyAdv) + 0 + (0 + 1) * (2 : ℝ≥0∞)⁻¹
          ≤ ((4 : ℝ≥0∞) / 3) * 1 * (32 : ℝ≥0∞)⁻¹ + (32 : ℝ≥0∞)⁻¹ + 0 + (0 + 1) * (2 : ℝ≥0∞)⁻¹ := by
            gcongr
      _ = (55 : ℝ≥0∞) / 96 := by
            have h496 : (4 : ℝ≥0∞) / 3 * 1 * (32 : ℝ≥0∞)⁻¹ = 4 * (96 : ℝ≥0∞)⁻¹ := by
              rw [mul_one, div_eq_mul_inv, mul_assoc,
                ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
              norm_num
            have h396 : (32 : ℝ≥0∞)⁻¹ = 3 * (96 : ℝ≥0∞)⁻¹ := by
              rw [show (96 : ℝ≥0∞) = 3 * 32 by norm_num,
                ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
            have h4896 : (2 : ℝ≥0∞)⁻¹ = 48 * (96 : ℝ≥0∞)⁻¹ := by
              rw [show (96 : ℝ≥0∞) = 48 * 2 by norm_num,
                ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
            rw [h496, h396, add_zero, zero_add, one_mul, h4896, ← add_mul, ← add_mul,
              div_eq_mul_inv]
            norm_num
  refine lt_of_le_of_lt hle ?_
  exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)

/-- **Workstream W2**: Numerical non-vacuity (`ToyNonVacuousStmt`: `0 < toyAdv ≤ toyBound < 1`). -/
theorem toy_non_vacuous : ToyNonVacuousStmt toyAdvVal toyBoundVal := by
  refine ⟨lt_of_lt_of_le ?_ (toyAdvOf_ge (Fin 64) 0), toyAdvOf_le_bound (Fin 64) 0, toyBound_lt_one⟩
  exact ENNReal.div_pos (by norm_num) (by norm_num)

/-- Concrete `4/3` density-ratio witness specialized to `toyC`. -/
theorem toy_density_ratio_sharp (H : Fin 64 → Fin 64)
    (k : (Fin 1 → Fin 64) × (Fin 1 → Fin 64)) :
    Pr{let _s ← $ᵗ Bool; let μ ← $ᵗ Bool; let row ← $ᵗ (Bool → Bool)}[
      ∃ j lt g w, evalEpochList toyC xor boolIdx H k μ row = some (j, lt, g, w) ∧
        oneAcceptingCell row] =
      ((4 : ℝ≥0∞) / 3) * (1 - (1 - successProb toyC H k) ^ 2) * 1 *
        Pr{let _s ← $ᵗ Bool; let lt ← $ᵗ Bool; let row ← $ᵗ (Bool → Bool)
           let simT ← toySim (toyC.base.pk k)}[
          ∃ o ∈ toyC.simOut H k simT, oneAcceptingCell (Function.update row lt o.2)] :=
  toyOf_density_ratio_sharp (Fin 64) H k

end Introspection.Script.TwoLevel.Toy
