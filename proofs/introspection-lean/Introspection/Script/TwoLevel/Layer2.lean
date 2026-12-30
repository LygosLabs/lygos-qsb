import Introspection.Script.TwoLevel.Interface
import Introspection.Script.Prob

/-! Workstream W3 (`Layer2.lean`):
    * Concrete `DigestReduction` instances (`idReduction`, `modReduction`,
      `secp256k1Reduction`) with proved modular-reduction bias bounds (no free slack).
    * Adaptive `EvalTree` scalar-reduction hybrid covering adversarial, honest-signer,
      and final-verifier `Hsig` evaluations (`budget.qSig + d * tries + d` calls).
    * Theorem F (`layer2_simulation` : `Layer2SimulationStmt`): Layer-2 public-hash
      simulation bridge for fixed-vault `d`-suffix BIP-143 (`encodeSig : Fin d × HashOut × L → SigPreimage`,
      no `m` serialized in the final preimage) to a Layer-1 adversary `A₁` over
      `Fin d → Scalar` with `ChalBudget A₁ budget.qSig` and `HashBudget A₁ budget.qH`.
    * Explicit bad-event bounds (`layer2_bad_bounds` : `Layer2BadBoundsStmt`):
      `prBadEncoding = 0`, `prSeedHit ≤ qKdf / |Seed|`, and
      `prBadHashTranscript ≤ (choose(nOut, 2) + qSig * nOut) / |HashOut|` where
      `nOut = qOut + E + 1`.
    * KDF-derived `fresh` bridge (`fresh_kdf_bridge` : `FreshKdfBridgeStmt`), plus
      pointwise fixed-`(H, k, a)` engine (`layer2_fixed_bound_gen`) supporting key-dependent
      contexts and `Hout`-dependent label checks (consumed by `SingleRO.lean`).
    * Concrete literal BIP-143 byte-layout satisfiability (`bip143_encoding_satisfiable`,
      `mode5_scriptCodes_injective`, `bip143EncodeSig_nonAll_disjoint`, and finite
      `bip143BoundedEncoding_satisfiable`), matching `crates/lygos-qsb/src/tx.rs:141`. -/

namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script
open scoped ENNReal

/-! ### 0. Concrete `DigestReduction` Instances (`id`, general `Fin M → Fin q`, `secp256k1`) -/

section ConcreteDigestReductions

/-- Identity reduction with zero bias (`Scalar → Scalar`). -/
def idReduction (Scalar : Type) [SampleableType Scalar] :
    DigestReduction Scalar Scalar where
  reduce := id
  Fiber := PUnit
  lift _ s := s
  reduce_lift _ _ := rfl
  bias := 0
  dom P := by
    have h1 :
        prEvent (do let _ ← $ᵗ PUnit; let s ← $ᵗ Scalar; P s) =
        prEvent (do let s ← $ᵗ Scalar; P s) := by
      simp [prEvent_norm]
    rw [h1, add_zero]

/-- Proved modular-reduction `DigestReduction (Fin M) (Fin q)` for any `0 < q ≤ M`:
    reduces a uniform `z : Fin M` modulo `q` with exact single-query domination bias
    `(M % q) / M` (covering every event `P : Fin M → ProbComp Prop` on the raw digest). -/
noncomputable def modReduction (M q : Nat) [NeZero M] [NeZero q] (hle : q ≤ M) :
    DigestReduction (Fin M) (Fin q) :=
  have hM : 0 < M := NeZero.pos M
  have hq : 0 < q := NeZero.pos q
  letI : NeZero (M / q) := ⟨Nat.ne_of_gt (Nat.div_pos hle hq)⟩
  { reduce := reduceMod M q hq
    Fiber := Fin (M / q)
    lift := fun f s =>
      ⟨f.val * q + s.val, by
        have hf : f.val + 1 ≤ M / q := f.isLt
        have hmul : (f.val + 1) * q ≤ (M / q) * q := Nat.mul_le_mul_right q hf
        have hdiv : (M / q) * q ≤ M := Nat.div_mul_le_self M q
        have hs : s.val < q := s.isLt
        nlinarith⟩
    reduce_lift := fun f s => by
      ext
      simp only [reduceMod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.isLt]
    bias := ((M % q : ℕ) : ℝ≥0∞) / M
    dom := fun P => by
      classical
      have hdiv_pos : 0 < M / q := Nat.div_pos hle hq
      have hkq_pos : 0 < (M / q) * q := Nat.mul_pos hdiv_pos hq
      have hkq_le : (M / q) * q ≤ M := Nat.div_mul_le_self M q
      have hM_eq : (M / q) * q + M % q = M := by
        rw [mul_comm]; exact Nat.div_add_mod M q
      -- Expand LHS as `(M : ℝ≥0∞)⁻¹ * ∑ z : Fin M, prEvent (P z)`.
      have hLHS :
          prEvent (do let z ← $ᵗ (Fin M); P z) =
            (M : ℝ≥0∞)⁻¹ * ∑ z : Fin M, prEvent (P z) := by
        have h := SampleableType.natCast_card_mul_prEvent_uniformSample_bind (α := Fin M) P id
        simp only [Fintype.card_fin] at h
        have hM_ne0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
        have hM_top : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
        calc prEvent (do let z ← $ᵗ (Fin M); P z)
            = (M : ℝ≥0∞)⁻¹ * ((M : ℝ≥0∞) * prEvent (do let z ← $ᵗ (Fin M); P z)) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hM_ne0 hM_top, one_mul]
          _ = (M : ℝ≥0∞)⁻¹ * ∑ z : Fin M, prEvent (P z) := by
              simpa [prEvent_norm] using congrArg ((M : ℝ≥0∞)⁻¹ * ·) h
      -- Expand RHS first term as `((M / q) * q : ℝ≥0∞)⁻¹ * ∑ fs, prEvent (P (lift fs.1 fs.2))`.
      let liftFn : Fin (M / q) × Fin q → Fin M := fun fs =>
        ⟨fs.1.val * q + fs.2.val, by
          have hf : fs.1.val + 1 ≤ M / q := fs.1.isLt
          have hmul : (fs.1.val + 1) * q ≤ (M / q) * q := Nat.mul_le_mul_right q hf
          have hs : fs.2.val < q := fs.2.isLt
          nlinarith⟩
      have hRHS :
          prEvent (do let f ← $ᵗ (Fin (M / q)); let s ← $ᵗ (Fin q); P (liftFn (f, s))) =
            (((M / q) * q : ℕ) : ℝ≥0∞)⁻¹ * ∑ fs : Fin (M / q) × Fin q, prEvent (P (liftFn fs)) := by
        have hprod :
            prEvent (do let f ← $ᵗ (Fin (M / q)); let s ← $ᵗ (Fin q); P (liftFn (f, s))) =
            prEvent (do let fs ← $ᵗ (Fin (M / q) × Fin q); P (liftFn fs)) := by
          have := SampleableType.prEvent_uniformSample_prod
            (α := Fin (M / q)) (β := Fin q) (fun _ => True)
          have hpair :
              prEvent (do let fs ← $ᵗ (Fin (M / q) × Fin q); P (liftFn fs)) =
              prEvent (do let f ← $ᵗ (Fin (M / q)); let s ← $ᵗ (Fin q); P (liftFn (f, s))) := by
            have h1 := SampleableType.natCast_card_mul_prEvent_uniformSample_bind
              (α := Fin (M / q) × Fin q) (fun fs => P (liftFn fs)) id
            have h2 := SampleableType.natCast_card_mul_prEvent_uniformSample_bind
              (α := Fin (M / q)) (fun f => do let s ← $ᵗ (Fin q); P (liftFn (f, s))) id
            have h3 (f : Fin (M / q)) := SampleableType.natCast_card_mul_prEvent_uniformSample_bind
              (α := Fin q) (fun s => P (liftFn (f, s))) id
            simp only [Fintype.card_prod, Fintype.card_fin] at h1 h2 h3
            have hsum :
                (((M / q) * q : ℕ) : ℝ≥0∞) *
                  prEvent (do let f ← $ᵗ (Fin (M / q)); let s ← $ᵗ (Fin q); P (liftFn (f, s))) =
                ∑ fs : Fin (M / q) × Fin q, prEvent (P (liftFn fs)) := by
              calc (((M / q) * q : ℕ) : ℝ≥0∞) *
                    prEvent (do let f ← $ᵗ (Fin (M / q)); let s ← $ᵗ (Fin q); P (liftFn (f, s)))
                  = (q : ℝ≥0∞) * (((M / q : ℕ) : ℝ≥0∞) *
                      prEvent (do let f ← $ᵗ (Fin (M / q)); let s ← $ᵗ (Fin q); P (liftFn (f, s)))) := by
                    rw [Nat.cast_mul, mul_comm ((M / q : ℕ) : ℝ≥0∞) (q : ℝ≥0∞), mul_assoc]
                _ = (q : ℝ≥0∞) * ∑ f : Fin (M / q),
                      prEvent (do let s ← $ᵗ (Fin q); P (liftFn (f, s))) := by
                    simpa [prEvent_norm] using congrArg ((q : ℝ≥0∞) * ·) h2
                _ = ∑ f : Fin (M / q), (q : ℝ≥0∞) *
                      prEvent (do let s ← $ᵗ (Fin q); P (liftFn (f, s))) := Finset.mul_sum _ _ _
                _ = ∑ f : Fin (M / q), ∑ s : Fin q, prEvent (P (liftFn (f, s))) := by
                    refine Finset.sum_congr rfl fun f _ => ?_
                    simpa [prEvent_norm] using h3 f
                _ = ∑ fs : Fin (M / q) × Fin q, prEvent (P (liftFn fs)) :=
                    (Fintype.sum_prod_type (fun fs => prEvent (P (liftFn fs)))).symm
            have hkq_ne0 : (((M / q) * q : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hkq_pos
            have hkq_top : (((M / q) * q : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
            have heq :
                (((M / q) * q : ℕ) : ℝ≥0∞) *
                  prEvent (do let fs ← $ᵗ (Fin (M / q) × Fin q); P (liftFn fs)) =
                (((M / q) * q : ℕ) : ℝ≥0∞) *
                  prEvent (do let f ← $ᵗ (Fin (M / q)); let s ← $ᵗ (Fin q); P (liftFn (f, s))) := by
              rw [hsum]
              simpa [prEvent_norm, Nat.cast_mul] using h1
            exact (ENNReal.mul_right_inj hkq_ne0 hkq_top).mp heq
          exact hpair.symm
        rw [hprod]
        have h1 := SampleableType.natCast_card_mul_prEvent_uniformSample_bind
          (α := Fin (M / q) × Fin q) (fun fs => P (liftFn fs)) id
        simp only [Fintype.card_prod, Fintype.card_fin] at h1
        have hkq_ne0 : (((M / q) * q : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hkq_pos
        have hkq_top : (((M / q) * q : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        calc prEvent (do let fs ← $ᵗ (Fin (M / q) × Fin q); P (liftFn fs))
            = (((M / q) * q : ℕ) : ℝ≥0∞)⁻¹ *
                ((((M / q) * q : ℕ) : ℝ≥0∞) *
                  prEvent (do let fs ← $ᵗ (Fin (M / q) × Fin q); P (liftFn fs))) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hkq_ne0 hkq_top, one_mul]
          _ = (((M / q) * q : ℕ) : ℝ≥0∞)⁻¹ *
                ∑ fs : Fin (M / q) × Fin q, prEvent (P (liftFn fs)) := by
              simpa [prEvent_norm, Nat.cast_mul] using
                congrArg ((((M / q) * q : ℕ) : ℝ≥0∞)⁻¹ * ·) h1
      rw [hLHS, hRHS]
      -- Split `∑ z : Fin M` into `z.val < (M / q) * q` and `(M / q) * q ≤ z.val`.
      let S_lo : Finset (Fin M) := Finset.univ.filter (fun z => z.val < (M / q) * q)
      let S_hi : Finset (Fin M) := Finset.univ.filter (fun z => ¬ z.val < (M / q) * q)
      have hsplit :
          ∑ z : Fin M, prEvent (P z) =
            (∑ z ∈ S_lo, prEvent (P z)) + ∑ z ∈ S_hi, prEvent (P z) := by
        simpa [S_lo, S_hi] using (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun z : Fin M => z.val < (M / q) * q) (fun z => prEvent (P z))).symm
      rw [hsplit, mul_add]
      refine add_le_add ?_ ?_
      · -- Low part: `liftFn` bijects `Fin (M / q) × Fin q` onto `S_lo`, and `M⁻¹ ≤ ((M / q) * q)⁻¹`.
        have hlift_inj : ∀ fs₁ fs₂ : Fin (M / q) × Fin q, liftFn fs₁ = liftFn fs₂ → fs₁ = fs₂ := by
          intro fs₁ fs₂ heq
          have hv : fs₁.1.val * q + fs₁.2.val = fs₂.1.val * q + fs₂.2.val :=
            congrArg Fin.val heq
          have hs_eq : fs₁.2.val = fs₂.2.val := by
            have h1 : (fs₁.1.val * q + fs₁.2.val) % q = fs₁.2.val := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt fs₁.2.isLt]
            have h2 : (fs₂.1.val * q + fs₂.2.val) % q = fs₂.2.val := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt fs₂.2.isLt]
            have hmod := congrArg (· % q) hv
            rw [h1, h2] at hmod
            exact hmod
          have hf_eq : fs₁.1.val = fs₂.1.val := by
            have hmul : fs₁.1.val * q = fs₂.1.val * q := by omega
            exact Nat.eq_of_mul_eq_mul_right hq hmul
          exact Prod.ext (Fin.ext hf_eq) (Fin.ext hs_eq)
        have hbij_sum :
            ∑ z ∈ S_lo, prEvent (P z) =
              ∑ fs : Fin (M / q) × Fin q, prEvent (P (liftFn fs)) := by
          symm
          refine Finset.sum_nbij liftFn ?_ ?_ ?_ (fun _ _ => rfl)
          · intro fs _
            simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and, liftFn]
            have hf : fs.1.val + 1 ≤ M / q := fs.1.isLt
            have hmul : (fs.1.val + 1) * q ≤ (M / q) * q := Nat.mul_le_mul_right q hf
            have hs : fs.2.val < q := fs.2.isLt
            nlinarith
          · intro fs₁ _ fs₂ _ heq
            exact hlift_inj fs₁ fs₂ heq
          · intro z hz
            rw [Finset.mem_coe] at hz
            simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            have hf_lt : z.val / q < M / q :=
              (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm] at hz; simpa [Nat.mul_comm] using hz)
            refine ⟨(⟨z.val / q, hf_lt⟩, ⟨z.val % q, Nat.mod_lt _ hq⟩),
              Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            apply Fin.ext
            dsimp only [liftFn]
            rw [mul_comm]
            exact Nat.div_add_mod z.val q
        rw [hbij_sum]
        have hinv : (M : ℝ≥0∞)⁻¹ ≤ (((M / q) * q : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
        gcongr
      · -- High part: each `prEvent (P z) ≤ 1` and `S_hi.card = M % q`.
        have hcard_lo : S_lo.card = (M / q) * q := by
          have hbij : S_lo.card = (Finset.univ : Finset (Fin (M / q) × Fin q)).card := by
            symm
            refine Finset.card_bij (fun fs _ => liftFn fs) ?_ ?_ ?_
            · intro fs _
              simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and, liftFn]
              have hf : fs.1.val + 1 ≤ M / q := fs.1.isLt
              have hmul : (fs.1.val + 1) * q ≤ (M / q) * q := Nat.mul_le_mul_right q hf
              have hs : fs.2.val < q := fs.2.isLt
              nlinarith
            · intro fs₁ _ fs₂ _ heq
              have hv : fs₁.1.val * q + fs₁.2.val = fs₂.1.val * q + fs₂.2.val :=
                congrArg Fin.val heq
              have hs_eq : fs₁.2.val = fs₂.2.val := by
                have h1 : (fs₁.1.val * q + fs₁.2.val) % q = fs₁.2.val := by
                  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt fs₁.2.isLt]
                have h2 : (fs₂.1.val * q + fs₂.2.val) % q = fs₂.2.val := by
                  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt fs₂.2.isLt]
                have hmod := congrArg (· % q) hv
                rw [h1, h2] at hmod
                exact hmod
              have hf_eq : fs₁.1.val = fs₂.1.val := by
                have : fs₁.1.val * q = fs₂.1.val * q := by omega
                exact Nat.eq_of_mul_eq_mul_right hq this
              exact Prod.ext (Fin.ext hf_eq) (Fin.ext hs_eq)
            · intro z hz
              simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              have hf_lt : z.val / q < M / q :=
                (Nat.div_lt_iff_lt_mul hq).mpr hz
              refine ⟨(⟨z.val / q, hf_lt⟩, ⟨z.val % q, Nat.mod_lt _ hq⟩), Finset.mem_univ _, ?_⟩
              apply Fin.ext
              dsimp only [liftFn]
              rw [mul_comm]
              exact Nat.div_add_mod z.val q
          simpa [Fintype.card_prod, Fintype.card_fin] using hbij
        have hcard_hi : S_hi.card = M % q := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
            (p := fun z : Fin M => z.val < (M / q) * q)
          simp only [Finset.card_univ, Fintype.card_fin] at htot
          change S_lo.card + S_hi.card = M at htot
          omega
        have hsum_hi : ∑ z ∈ S_hi, prEvent (P z) ≤ (M % q : ℝ≥0∞) := by
          calc ∑ z ∈ S_hi, prEvent (P z)
              ≤ ∑ _z ∈ S_hi, (1 : ℝ≥0∞) := Finset.sum_le_sum fun z _ => prEvent_le_one _
            _ = (S_hi.card : ℝ≥0∞) := by simp
            _ = (M % q : ℝ≥0∞) := by rw [hcard_hi]
        calc (M : ℝ≥0∞)⁻¹ * ∑ z ∈ S_hi, prEvent (P z)
            ≤ (M : ℝ≥0∞)⁻¹ * (M % q : ℝ≥0∞) := by gcongr
          _ = ((M % q : ℕ) : ℝ≥0∞) / M := by rw [div_eq_mul_inv, mul_comm] }

/-- Concrete `secp256k1` modular reduction `Fin (2 ^ 256) → Fin secpQ` with proved
    single-query bias `(2 ^ 256 - secpQ) / 2 ^ 256` (`≈ 2 ^ (-127.57)`). -/
instance : NeZero secpQ := ⟨by unfold secpQ; norm_num⟩

noncomputable def secp256k1Reduction : DigestReduction (Fin (2 ^ 256)) (Fin secpQ) :=
  modReduction (2 ^ 256) secpQ (by unfold secpQ; norm_num)

theorem secp256k1Reduction_bias :
    secp256k1Reduction.bias = ((2 ^ 256 - secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  dsimp only [secp256k1Reduction, modReduction]
  have hmod : 2 ^ 256 % secpQ = 2 ^ 256 - secpQ := by
    unfold secpQ
    norm_num
  rw [hmod]

end ConcreteDigestReductions

section Layer2Engine

variable {X V K P N S_sig M S L G : Type} {t : Nat}
variable {Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest Scalar : Type}

/-! ### 1. Probability helpers -/

theorem prEvent_iff {α : Type} (mx : ProbComp α) (p q : α → Prop)
    (h : ∀ x, p x ↔ q x) :
    Pr{let x ← mx}[p x] = Pr{let x ← mx}[q x] :=
  le_antisymm (prEvent_mono mx p q fun x hx => (h x).mp hx)
    (prEvent_mono mx q p fun x hx => (h x).mpr hx)

theorem prEvent_uniformSample_true (α : Type) [SampleableType α] :
    Pr{let _ ← $ᵗ α}[True] = 1 := by
  rw [SampleableType.prEvent_uniformSample_eq_one_iff]
  intro _
  trivial

/-- On any uniform sampleable type `Ω`, an injection `{ω // P ω} → {ω // Q ω}` implies
    `Pr[P] ≤ Pr[Q]`. -/
private theorem prEvent_uniformSample_le_of_inj {Ω : Type} [SampleableType Ω]
    (P Q : Ω → Prop) (f : {ω : Ω // P ω} → {ω : Ω // Q ω}) (hf : Function.Injective f) :
    Pr{let ω ← $ᵗ Ω}[P ω] ≤ Pr{let ω ← $ᵗ Ω}[Q ω] := by
  classical
  let : Fintype Ω := Fintype.ofFinite Ω
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  have hcard : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card := by
    have h1 : (Finset.univ.filter P).card = Fintype.card {ω : Ω // P ω} := by
      rw [Fintype.card_subtype]
    have h2 : (Finset.univ.filter Q).card = Fintype.card {ω : Ω // Q ω} := by
      rw [Fintype.card_subtype]
    rw [h1, h2]
    exact Fintype.card_le_of_injective f hf
  gcongr

/-- Dropping an independent uniform sample preserves an event probability. -/
theorem pr_add_unused {α β : Type} [SampleableType β] (mx : ProbComp α) (E : α → Prop) :
    Pr{let a ← mx; let _ ← $ᵗ β}[E a] = Pr{let a ← mx}[E a] := by
  have h := prEvent_bind_bind_and mx ($ᵗ β) E (fun _ => True)
  simp only [and_true, prEvent_uniformSample_true, mul_one] at h
  exact h

theorem prEvent_bind_le_add {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (ε : ℝ≥0∞) (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a) + ε) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + ε := by
  have h1 := prEvent_bind_le_combo mx f g (fun _ => pure False) 1 ε (fun a ha => by
    have h0 : prEvent (pure False : ProbComp Prop) = 0 := by simp
    simpa only [one_mul, h0, add_zero] using h a ha)
  have h0 : prEvent (mx >>= fun _ => (pure False : ProbComp Prop)) = 0 :=
    le_antisymm (prEvent_bind_le' mx (fun _ => pure False) 0 fun _ _ => by simp) zero_le
  simpa only [one_mul, h0, add_zero] using h1

/-- Reorder the standard Layer-2 experiment so `H, k, a` are drawn before the four
    remaining independent oracles `(HkdfSalt, HkdfMask, Hout, Hsig)` and `seed`. -/
private theorem pr_layer2_base_reorder
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage] [SampleableType RawDigest]
    [SampleableType S] [SampleableType L]
    {W : Type}
    (c : Construction X V K P N S_sig t W G)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (E : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L →
      K → Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage → Seed → Prop) :
    Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
          (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
          (RawDigest := RawDigest) (S := S) (L := L)
       let k ← c.base.keygen o.H
       let a ← adv (c.base.pk k)
       let seed ← $ᵗ Seed}[E o k a seed] =
    Pr{let H ← $ᵗ (X → V)
       let k ← c.base.keygen H
       let a ← adv (c.base.pk k)
       let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                      (OutPreimage → HashOut) × (SigPreimage → RawDigest) × Seed)}[
      E { H, HkdfSalt := rest.1, HkdfMask := rest.2.1,
          Hout := rest.2.2.1, Hsig := rest.2.2.2.1 } k a rest.2.2.2.2] := by
  unfold sampleLayer2Oracles
  simp only [prEvent_norm]
  refine prEvent_bind_congr' ($ᵗ (X → V)) _ _ fun H => ?_
  let mx : ProbComp ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
      (OutPreimage → HashOut) × (SigPreimage → RawDigest)) := do
    let s ← $ᵗ (Seed × KdfIdx → S)
    let m ← $ᵗ (Seed × KdfIdx → L)
    let ho ← $ᵗ (OutPreimage → HashOut)
    let hs ← $ᵗ (SigPreimage → RawDigest)
    pure (s, m, ho, hs)
  let my : ProbComp (K × Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) := do
    let k ← c.base.keygen H
    let a ← adv (c.base.pk k)
    pure (k, a)
  have h1 :
      Pr{let s ← $ᵗ (Seed × KdfIdx → S)
         let m ← $ᵗ (Seed × KdfIdx → L)
         let ho ← $ᵗ (OutPreimage → HashOut)
         let hs ← $ᵗ (SigPreimage → RawDigest)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let seed ← $ᵗ Seed}[
        E { H, HkdfSalt := s, HkdfMask := m, Hout := ho, Hsig := hs } k a seed] =
      prEvent (mx >>= fun r => my >>= fun ka =>
        (fun seed => E { H, HkdfSalt := r.1, HkdfMask := r.2.1, Hout := r.2.2.1, Hsig := r.2.2.2 }
          ka.1 ka.2 seed) <$> ($ᵗ Seed)) := by
    simp only [mx, my, prEvent_norm]
  rw [h1, prEvent_swap mx my]
  simp only [mx, my, prEvent_norm]
  refine prEvent_bind_congr' (c.base.keygen H) _ _ fun k =>
    prEvent_bind_congr' (adv (c.base.pk k)) _ _ fun a => ?_
  symm
  rw [SampleableType.prEvent_uniformSample_prod]
  refine prEvent_bind_congr' ($ᵗ (Seed × KdfIdx → S)) _ _ fun s => ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  refine prEvent_bind_congr' ($ᵗ (Seed × KdfIdx → L)) _ _ fun m => ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  refine prEvent_bind_congr' ($ᵗ (OutPreimage → HashOut)) _ _ fun ho => ?_
  rw [SampleableType.prEvent_uniformSample_prod]

/-! ### 2. Generic honest-signer specification (unifying `two-level` and `fresh`) -/

/-- Minimal interface for a deterministic honest signer reading `chal` only at
    `(m, ρ)` for `ρ ∈ labelsOf ss μs` (length `tries`), where every `ρ.1` equals
    `saltOf ss e` for some `e : Fin E`. -/
structure HonestSignSpec (X V K M S L W G : Type) (E : Nat) where
  saltOf : (Fin E → S) → Fin E → S
  tries : Nat
  labelsOf : (Fin E → S) → (Fin E → L) → List (S × L)
  labelsOf_length : ∀ ss μs, (labelsOf ss μs).length = tries
  labelsOf_salt : ∀ ss μs ρ, ρ ∈ labelsOf ss μs → ∃ e : Fin E, ρ.1 = saltOf ss e
  sign : (X → V) → (M × (S × L) → W) → K → M → (Fin E → S) → (Fin E → L) → Option ((S × L) × G)
  congr_labels : ∀ H chal₁ chal₂ k m ss μs,
    (∀ ρ ∈ labelsOf ss μs, chal₁ (m, ρ) = chal₂ (m, ρ)) →
    sign H chal₁ k m ss μs = sign H chal₂ k m ss μs

theorem HonestSignSpec.congr {W : Type} {E : Nat}
    (spec : HonestSignSpec X V K M S L W G E)
    (H : X → V) (chal₁ chal₂ : M × (S × L) → W) (k : K) (m : M)
    (ss : Fin E → S) (μs : Fin E → L)
    (h : ∀ e lt, chal₁ (m, (spec.saltOf ss e, lt)) = chal₂ (m, (spec.saltOf ss e, lt))) :
    spec.sign H chal₁ k m ss μs = spec.sign H chal₂ k m ss μs := by
  refine spec.congr_labels H chal₁ chal₂ k m ss μs fun ρ hρ => ?_
  obtain ⟨e, he⟩ := spec.labelsOf_salt ss μs ρ hρ
  rcases ρ with ⟨s, lt⟩
  dsimp only at he
  rw [he]
  exact h e lt

def twoLevelSpec {W : Type}
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) :
    HonestSignSpec X V K M S L W G E where
  saltOf ss e := ss e
  tries := sched.totalTries
  labelsOf ss μs := scheduleLabels act sched ss μs
  labelsOf_length ss μs := by
    unfold scheduleLabels EpochSchedule.totalTries
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_finRange]
    rw [← Fin.sum_univ_def]
  labelsOf_salt ss μs ρ hρ := by
    unfold scheduleLabels at hρ
    rw [List.mem_flatMap] at hρ
    obtain ⟨e, -, hρe⟩ := hρ
    rw [List.mem_map] at hρe
    obtain ⟨j, -, rfl⟩ := hρe
    exact ⟨e, rfl⟩
  sign H chal k m ss μs := signTwoLevel c act sched H chal k m ss μs
  congr_labels H chal₁ chal₂ k m ss μs h := by
    unfold signTwoLevel EpochWin.pub idealEpochs
    have hfind : ∀ (es : List (Fin E)),
        (∀ e ∈ es, ∀ j : Fin (sched.size e),
          chal₁ (m, (ss e, act (sched.index e j) (μs e))) =
            chal₂ (m, (ss e, act (sched.index e j) (μs e)))) →
        ((es.findSome? fun e =>
          (evalEpochList c act (sched.index e) H k (μs e) (fun lt => chal₁ (m, (ss e, lt)))).map
            fun ⟨j, lt, g, w⟩ =>
              ({ epoch := e, rank := j, salt := ss e, mask := μs e,
                 locktime := lt, payload := g, challenge := w,
                 row := fun lt' => chal₁ (m, (ss e, lt')) } : EpochWin S L W G sched)).map
            fun w => ((w.salt, w.locktime), w.payload)) =
        ((es.findSome? fun e =>
          (evalEpochList c act (sched.index e) H k (μs e) (fun lt => chal₂ (m, (ss e, lt)))).map
            fun ⟨j, lt, g, w⟩ =>
              ({ epoch := e, rank := j, salt := ss e, mask := μs e,
                 locktime := lt, payload := g, challenge := w,
                 row := fun lt' => chal₂ (m, (ss e, lt')) } : EpochWin S L W G sched)).map
            fun w => ((w.salt, w.locktime), w.payload)) := by
      intro es hes
      induction es with
      | nil => rfl
      | cons e rest ih =>
        have heval :
            evalEpochList c act (sched.index e) H k (μs e) (fun lt => chal₁ (m, (ss e, lt))) =
            evalEpochList c act (sched.index e) H k (μs e) (fun lt => chal₂ (m, (ss e, lt))) := by
          unfold evalEpochList
          have hfn : ∀ (js : List (Fin (sched.size e))),
              (js.findSome? fun j =>
                (c.search H k (chal₁ (m, (ss e, act (sched.index e j) (μs e))))).map
                  fun g => (j, act (sched.index e j) (μs e), g,
                    chal₁ (m, (ss e, act (sched.index e j) (μs e))))) =
              (js.findSome? fun j =>
                (c.search H k (chal₂ (m, (ss e, act (sched.index e j) (μs e))))).map
                  fun g => (j, act (sched.index e j) (μs e), g,
                    chal₂ (m, (ss e, act (sched.index e j) (μs e))))) := by
            intro js
            induction js with
            | nil => rfl
            | cons j js' ihj =>
              simp only [List.findSome?_cons]
              rw [hes e List.mem_cons_self j, ihj]
          exact hfn (List.finRange (sched.size e))
        simp only [List.findSome?_cons, heval]
        cases evalEpochList c act (sched.index e) H k (μs e) (fun lt => chal₂ (m, (ss e, lt))) with
        | none =>
          exact ih fun e' he' => hes e' (List.mem_cons_of_mem e he')
        | some v =>
          rfl
    have hmem : ∀ e ∈ List.finRange E, ∀ j : Fin (sched.size e),
        chal₁ (m, (ss e, act (sched.index e j) (μs e))) =
          chal₂ (m, (ss e, act (sched.index e j) (μs e))) := by
      intro e _ j
      refine h (ss e, act (sched.index e j) (μs e)) ?_
      unfold scheduleLabels
      rw [List.mem_flatMap]
      refine ⟨e, List.mem_finRange e, ?_⟩
      rw [List.mem_map]
      exact ⟨j, List.mem_finRange j, rfl⟩
    exact hfind (List.finRange E) hmem

def freshSpec {W : Type}
    (c : Construction X V K P N S_sig t W G)
    (ι : S ↪ S × L) (T : Nat) :
    HonestSignSpec X V K M S L W G T where
  saltOf ss j := (ι (ss j)).1
  tries := T
  labelsOf ss _ := List.ofFn (fun j => ι (ss j))
  labelsOf_length _ _ := List.length_ofFn
  labelsOf_salt ss _ ρ hρ := by
    rw [List.mem_ofFn] at hρ
    obtain ⟨j, rfl⟩ := hρ
    exact ⟨j, rfl⟩
  sign H chal k m ss _ := c.sign H chal k m (fun j => ι (ss j))
  congr_labels H chal₁ chal₂ k m ss _ h := by
    unfold Construction.sign
    congr 2
    refine congrArg List.ofFn ?_
    funext j
    have hj : chal₁ (m, ι (ss j)) = chal₂ (m, ι (ss j)) :=
      h (ι (ss j)) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    exact congrArg (Prod.mk (ι (ss j))) hj

/-- Generic Layer-2 execution trace for any `HonestSignSpec`. -/
def genTranscript {d : Nat} [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
    (k : K) (seed : Seed)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    List Seed × List OutPreimage × List (SigPreimage × List HashOut) :=
  let (mv, kdf1, out1, sig1, seen1) := a.trace o []
  match mv with
  | .output m ρ _ =>
    (kdf1, out1 ++ [enc.encodeOut (m, ρ.1)], sig1)
  | .request m next =>
    let ss : Fin E → S := fun e => o.HkdfSalt (seed, embedIdx e)
    let μs : Fin E → L := fun e => o.HkdfMask (seed, embedIdx e)
    let chal := layer2Chal enc red o.Hout o.Hsig
    let rep := spec.sign o.H chal k m ss μs
    let (out, kdf2, out2, sig2, _) := (next rep).trace o seen1
    let honestOut := List.ofFn (fun e : Fin E => enc.encodeOut (m, spec.saltOf ss e))
    (kdf1 ++ kdf2, out1 ++ honestOut ++ out2 ++ [enc.encodeOut (out.1, out.2.1.1)], sig1 ++ sig2)

/-! ### 3. Adaptive `EvalTree` scalar-reduction hybrid (adversary + honest signer + verifier) -/

/-- Adaptive decision tree querying a single oracle table `D → A` and ending in a `Prop`. -/
private inductive EvalTree (D A : Type) where
  | done (p : Prop)
  | query (sp : D) (next : A → EvalTree D A)

private def EvalTree.eval {D A : Type} (f : D → A) : EvalTree D A → Prop
  | .done p => p
  | .query sp next => (next (f sp)).eval f

private def EvalTree.Fresh {D A : Type} : List D → EvalTree D A → Prop
  | _, .done _ => True
  | avoid, .query sp next => sp ∉ avoid ∧ ∀ z, (next z).Fresh (sp :: avoid)

private def EvalTree.Depth {D A : Type} : Nat → EvalTree D A → Prop
  | _, .done _ => True
  | 0, .query _ _ => False
  | n + 1, .query _ next => ∀ z, (next z).Depth n

private theorem evalTree_depth_mono {D A : Type} {t : EvalTree D A} {n₁ n₂ : Nat}
    (hle : n₁ ≤ n₂) (hd : t.Depth n₁) : t.Depth n₂ := by
  induction t generalizing n₁ n₂ with
  | done _ => cases n₂ <;> trivial
  | query sp next ih =>
    cases n₁ with
    | zero => exact False.elim hd
    | succ m₁ =>
      cases n₂ with
      | zero => omega
      | succ m₂ =>
        intro z
        exact ih z (by omega) (hd z)

private theorem evalTree_eval_update_of_fresh {D A : Type} [DecidableEq D]
    (t : EvalTree D A) (avoid : List D) (hfresh : t.Fresh avoid)
    (f : D → A) (sp₀ : D) (hsp₀ : sp₀ ∈ avoid) (z : A) :
    t.eval (Function.update f sp₀ z) ↔ t.eval f := by
  induction t generalizing avoid with
  | done _ => rfl
  | query sp next ih =>
    obtain ⟨hsp_not, hnext⟩ := hfresh
    have hne : sp ≠ sp₀ := fun h => hsp_not (h ▸ hsp₀)
    simp only [EvalTree.eval, Function.update_of_ne hne]
    exact ih (f sp) (sp :: avoid) (hnext (f sp)) (List.mem_cons_of_mem sp hsp₀)

/-- Master adaptive scalar-reduction hybrid lemma: on any fresh `EvalTree` of depth `≤ N`,
    replacing a uniform `RawDigest` table by `red.lift ∘ (fFib, fS)` increases event
    probability by at most `N * red.bias`. -/
private theorem evalTree_reduction_le
    {D RawDigest Scalar : Type} [Fintype D] [DecidableEq D]
    [SampleableType RawDigest] [SampleableType Scalar]
    (red : DigestReduction RawDigest Scalar)
    (t : EvalTree D RawDigest) (avoid : List D) (N : Nat)
    (hfresh : t.Fresh avoid) (hdepth : t.Depth N) :
    Pr{let fRaw ← $ᵗ (D → RawDigest)}[t.eval fRaw] ≤
      Pr{let fFib ← $ᵗ (D → red.Fiber)
         let fS ← $ᵗ (D → Scalar)}[t.eval (fun sp => red.lift (fFib sp) (fS sp))] +
        (N : ℝ≥0∞) * red.bias := by
  induction t generalizing avoid N with
  | done p =>
    simp only [EvalTree.eval]
    have hconst : ∀ (α : Type) [SampleableType α],
        Pr{let _ ← $ᵗ α}[p] = prEvent (pure p : ProbComp Prop) := by
      intro α _
      simpa using pr_add_unused (β := α) (pure ()) (fun _ => p)
    have h1 : Pr{let fRaw ← $ᵗ (D → RawDigest)}[p] = prEvent (pure p : ProbComp Prop) :=
      hconst (D → RawDigest)
    have h2 :
        Pr{let fFib ← $ᵗ (D → red.Fiber); let fS ← $ᵗ (D → Scalar)}[p] =
          prEvent (pure p : ProbComp Prop) := by
      rw [prEvent_bind_congr' ($ᵗ (D → red.Fiber)) _ _ fun _ => hconst (D → Scalar)]
      simpa only [prEvent_norm] using hconst (D → red.Fiber)
    rw [h1, h2]
    exact le_self_add
  | query sp next ih =>
    cases N with
    | zero => exact False.elim hdepth
    | succ n =>
      obtain ⟨hsp_not, hfresh_next⟩ := hfresh
      -- Step 1: split `fRaw` at `sp` using freshness.
      rw [prEvent_uniformTable_update (R := fun _ => RawDigest) sp]
      have hL :
          Pr{let z ← $ᵗ RawDigest; let fRaw ← $ᵗ (D → RawDigest)}[
            (EvalTree.query sp next).eval (Function.update fRaw sp z)] =
          prEvent (do
            let z ← $ᵗ RawDigest
            (fun fRaw => (next z).eval fRaw) <$> ($ᵗ (D → RawDigest))) := by
        refine prEvent_bind_congr' ($ᵗ RawDigest) _ _ fun z =>
          prEvent_iff _ _ _ fun fRaw => ?_
        simp only [EvalTree.eval, Function.update_self]
        exact evalTree_eval_update_of_fresh (next z) (sp :: avoid) (hfresh_next z)
          fRaw sp List.mem_cons_self z
      rw [hL]
      -- Step 2: apply `red.dom` on the single draw `z ← $ᵗ RawDigest`.
      have hdom := red.dom (fun z => (fun fRaw => (next z).eval fRaw) <$> ($ᵗ (D → RawDigest)))
      -- Step 3: apply IH inside `(fib, s)` using `prEvent_bind_le_add`.
      have hIH_step :
          prEvent (do
            let fib ← $ᵗ red.Fiber
            let s ← $ᵗ Scalar
            (fun fRaw => (next (red.lift fib s)).eval fRaw) <$> ($ᵗ (D → RawDigest))) ≤
          prEvent (do
            let fib ← $ᵗ red.Fiber
            let s ← $ᵗ Scalar
            let fFib ← $ᵗ (D → red.Fiber)
            let fS ← $ᵗ (D → Scalar)
            pure ((next (red.lift fib s)).eval (fun x => red.lift (fFib x) (fS x)))) +
            (n : ℝ≥0∞) * red.bias := by
        refine prEvent_bind_le_add ($ᵗ red.Fiber) _ _ ((n : ℝ≥0∞) * red.bias) fun fib _ => ?_
        refine prEvent_bind_le_add ($ᵗ Scalar) _ _ ((n : ℝ≥0∞) * red.bias) fun s _ => ?_
        simpa only [prEvent_norm] using
          ih (red.lift fib s) (sp :: avoid) n (hfresh_next _) (hdepth _)
      -- Step 4: reassemble `(fib, s, fFib, fS)` into `(fFib, fS)` via `prEvent_uniformTable_update`!
      have hR :
          prEvent (do
            let fib ← $ᵗ red.Fiber
            let s ← $ᵗ Scalar
            let fFib ← $ᵗ (D → red.Fiber)
            let fS ← $ᵗ (D → Scalar)
            pure ((next (red.lift fib s)).eval (fun x => red.lift (fFib x) (fS x)))) =
          Pr{let fFib ← $ᵗ (D → red.Fiber)
             let fS ← $ᵗ (D → Scalar)}[
            (EvalTree.query sp next).eval (fun x => red.lift (fFib x) (fS x))] := by
        symm
        let eFS : ((D → red.Fiber) × (D → Scalar)) ≃ (D → red.Fiber × Scalar) :=
          { toFun := fun p x => (p.1 x, p.2 x)
            invFun := fun g => (fun x => (g x).1, fun x => (g x).2)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        have h1 :
            Pr{let fFib ← $ᵗ (D → red.Fiber)
               let fS ← $ᵗ (D → Scalar)}[
              (EvalTree.query sp next).eval (fun x => red.lift (fFib x) (fS x))] =
            Pr{let g ← $ᵗ (D → red.Fiber × Scalar)}[
              (EvalTree.query sp next).eval (fun x => red.lift (g x).1 (g x).2)] := by
          refine (SampleableType.prEvent_uniformSample_prod
            (fun p : (D → red.Fiber) × (D → Scalar) =>
              (EvalTree.query sp next).eval (fun x => red.lift (p.1 x) (p.2 x)))).symm.trans ?_
          exact SampleableType.prEvent_uniformSample_equiv eFS
            (fun g => (EvalTree.query sp next).eval (fun x => red.lift (g x).1 (g x).2))
        rw [h1, prEvent_uniformTable_update (R := fun _ => red.Fiber × Scalar) sp]
        have h2 :
            Pr{let u ← $ᵗ (red.Fiber × Scalar)
               let g ← $ᵗ (D → red.Fiber × Scalar)}[
              (EvalTree.query sp next).eval
                (fun x => red.lift (Function.update g sp u x).1 (Function.update g sp u x).2)] =
            Pr{let u ← $ᵗ (red.Fiber × Scalar)
               let g ← $ᵗ (D → red.Fiber × Scalar)}[
              (next (red.lift u.1 u.2)).eval (fun x => red.lift (g x).1 (g x).2)] := by
          refine prEvent_bind_congr' ($ᵗ (red.Fiber × Scalar)) _ _ fun u =>
            prEvent_iff _ _ _ fun g => ?_
          have hfn :
              (fun x => red.lift (Function.update g sp u x).1 (Function.update g sp u x).2) =
              Function.update (fun x => red.lift (g x).1 (g x).2) sp (red.lift u.1 u.2) := by
            funext x
            by_cases hx : x = sp
            · subst hx; simp
            · simp [hx]
          rw [hfn]
          simp only [EvalTree.eval, Function.update_self]
          exact evalTree_eval_update_of_fresh (next (red.lift u.1 u.2)) (sp :: avoid)
            (hfresh_next _) _ sp List.mem_cons_self _
        rw [h2, pr_swap ($ᵗ (red.Fiber × Scalar)) ($ᵗ (D → red.Fiber × Scalar))]
        have h3 :
            Pr{let g ← $ᵗ (D → red.Fiber × Scalar)
               let u ← $ᵗ (red.Fiber × Scalar)}[
              (next (red.lift u.1 u.2)).eval (fun x => red.lift (g x).1 (g x).2)] =
            Pr{let g ← $ᵗ (D → red.Fiber × Scalar)
               let fib ← $ᵗ red.Fiber
               let s ← $ᵗ Scalar}[
              (next (red.lift fib s)).eval (fun x => red.lift (g x).1 (g x).2)] :=
          prEvent_bind_congr' ($ᵗ (D → red.Fiber × Scalar)) _ _ fun g =>
            SampleableType.prEvent_uniformSample_prod
              (fun u : red.Fiber × Scalar =>
                (next (red.lift u.1 u.2)).eval (fun x => red.lift (g x).1 (g x).2))
        rw [h3, pr_rotate ($ᵗ (D → red.Fiber × Scalar)) ($ᵗ red.Fiber) ($ᵗ Scalar)]
        simp only [prEvent_norm]
        refine prEvent_bind_congr' ($ᵗ red.Fiber) _ _ fun fib =>
          prEvent_bind_congr' ($ᵗ Scalar) _ _ fun s => ?_
        symm
        refine (SampleableType.prEvent_uniformSample_prod
          (fun p : (D → red.Fiber) × (D → Scalar) =>
            (next (red.lift fib s)).eval (fun x => red.lift (p.1 x) (p.2 x)))).symm.trans ?_
        exact SampleableType.prEvent_uniformSample_equiv eFS
          (fun g => (next (red.lift fib s)).eval (fun x => red.lift (g x).1 (g x).2))
      calc prEvent (do
              let z ← $ᵗ RawDigest
              (fun fRaw => (next z).eval fRaw) <$> ($ᵗ (D → RawDigest)))
          ≤ prEvent (do
              let fib ← $ᵗ red.Fiber
              let s ← $ᵗ Scalar
              (fun fRaw => (next (red.lift fib s)).eval fRaw) <$> ($ᵗ (D → RawDigest))) +
            red.bias := hdom
        _ ≤ Pr{let fFib ← $ᵗ (D → red.Fiber)
               let fS ← $ᵗ (D → Scalar)}[
              (EvalTree.query sp next).eval (fun x => red.lift (fFib x) (fS x))] +
            (n : ℝ≥0∞) * red.bias + red.bias := by
            rw [← hR]
            exact add_le_add hIH_step le_rfl
        _ = Pr{let fFib ← $ᵗ (D → red.Fiber)
               let fS ← $ᵗ (D → Scalar)}[
              (EvalTree.query sp next).eval (fun x => red.lift (fFib x) (fS x))] +
            ((n + 1 : ℕ) : ℝ≥0∞) * red.bias := by
            rw [add_assoc, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-! #### Cached `EvalTree` helpers and `buildSigEvalTree` for a full Layer-2 run -/

private def querySig [DecidableEq SigPreimage]
    (sp : SigPreimage) (cache : List (SigPreimage × RawDigest))
    (cont : RawDigest → List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest) :
    EvalTree SigPreimage RawDigest :=
  match cache.lookup sp with
  | some z => cont z cache
  | none => .query sp fun z => cont z ((sp, z) :: cache)

private def querySigList [DecidableEq SigPreimage] :
    List SigPreimage → List (SigPreimage × RawDigest) →
    (List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest) →
    EvalTree SigPreimage RawDigest
  | [], cache, cont => cont cache
  | sp :: sps, cache, cont =>
      querySig sp cache fun _ cache' => querySigList sps cache' cont

private def buildSigStrat {α : Type} [DecidableEq SigPreimage]
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (cont : α × List Seed × List OutPreimage × List (SigPreimage × List HashOut) × List HashOut →
      List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest) :
    Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α →
    List HashOut → List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest
  | .done out, seen, cache => cont (out, [], [], [], seen) cache
  | .hash x next, seen, cache =>
      buildSigStrat H HkdfSalt HkdfMask Hout cont (next (H x)) seen cache
  | .kdfSalt sd idx next, seen, cache =>
      buildSigStrat H HkdfSalt HkdfMask Hout
        (fun r cache' => cont (r.1, sd :: r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2) cache')
        (next (HkdfSalt (sd, idx))) seen cache
  | .kdfMask sd idx next, seen, cache =>
      buildSigStrat H HkdfSalt HkdfMask Hout
        (fun r cache' => cont (r.1, sd :: r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2) cache')
        (next (HkdfMask (sd, idx))) seen cache
  | .hashOut p next, seen, cache =>
      let h := Hout p
      buildSigStrat H HkdfSalt HkdfMask Hout
        (fun r cache' => cont (r.1, r.2.1, p :: r.2.2.1, r.2.2.2.1, r.2.2.2.2) cache')
        (next h) (h :: seen) cache
  | .hashSig sp next, seen, cache =>
      querySig sp cache fun z cache' =>
        buildSigStrat H HkdfSalt HkdfMask Hout
          (fun r cache'' =>
            cont (r.1, r.2.1, r.2.2.1, (sp, seen) :: r.2.2.2.1, r.2.2.2.2) cache'')
          (next z) seen cache'

private def sigPreimagesOf {d : Nat}
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (Hout : OutPreimage → HashOut) (ls : List (M × (S × L))) : List SigPreimage :=
  ls.flatMap fun l =>
    (List.finRange d).map fun i =>
      enc.encodeSig (i, Hout (enc.encodeOut (l.1, l.2.1)), l.2.2)

private theorem sigPreimagesOf_length {d : Nat}
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (Hout : OutPreimage → HashOut) (ls : List (M × (S × L))) :
    (sigPreimagesOf enc Hout ls).length = ls.length * d := by
  unfold sigPreimagesOf
  rw [List.length_flatMap]
  simp [List.length_map, List.length_finRange, List.sum_replicate, smul_eq_mul]

private def chalFromCache {d : Nat} [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    (s₀ : Scalar)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (Hout : OutPreimage → HashOut)
    (cache : List (SigPreimage × RawDigest)) :
    M × (S × L) → (Fin d → Scalar) :=
  fun l i =>
    match cache.lookup (enc.encodeSig (i, Hout (enc.encodeOut (l.1, l.2.1)), l.2.2)) with
    | some z => red.reduce z
    | none => s₀

private def SigCacheEq (Hsig : SigPreimage → RawDigest)
    (cache : List (SigPreimage × RawDigest)) : Prop :=
  ∀ sp z, (sp, z) ∈ cache → Hsig sp = z

private theorem mem_of_lookup_eq_some_gen {α β : Type} [DecidableEq α] :
    ∀ {cache : List (α × β)} {a : α} {b : β},
      cache.lookup a = some b → (a, b) ∈ cache
  | [], _, _, hl => by simp [List.lookup] at hl
  | (a', b') :: rest, a, b, hl => by
    simp only [List.lookup] at hl
    cases heq : (a == a') with
    | true =>
      rw [heq] at hl
      have ha : a = a' := beq_iff_eq.mp heq
      have hb : b' = b := Option.some.inj hl
      subst ha; subst hb
      exact List.mem_cons_self
    | false =>
      rw [heq] at hl
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_gen hl)

private theorem not_mem_fst_of_lookup_eq_none_gen {α β : Type} [DecidableEq α] :
    ∀ {cache : List (α × β)} {a : α},
      cache.lookup a = none → a ∉ cache.map Prod.fst
  | [], _, _ => by simp
  | (a', b') :: rest, a, hl => by
    simp only [List.lookup] at hl
    cases heq : (a == a') with
    | true => rw [heq] at hl; simp at hl
    | false =>
      rw [heq] at hl
      have hne : a ≠ a' := fun h => by simp [h] at heq
      intro hmem
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact hne rfl
      · exact not_mem_fst_of_lookup_eq_none_gen hl hrest

private theorem querySig_fresh [DecidableEq SigPreimage]
    (sp : SigPreimage) (cache : List (SigPreimage × RawDigest))
    (cont : RawDigest → List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest)
    (h1 : ∀ z, cache.lookup sp = some z → (cont z cache).Fresh (cache.map Prod.fst))
    (h2 : cache.lookup sp = none →
      ∀ z, (cont z ((sp, z) :: cache)).Fresh (sp :: cache.map Prod.fst)) :
    (querySig sp cache cont).Fresh (cache.map Prod.fst) := by
  unfold querySig
  cases hl : cache.lookup sp with
  | some z => exact h1 z hl
  | none => exact ⟨not_mem_fst_of_lookup_eq_none_gen hl, h2 hl⟩

private theorem querySig_depth [DecidableEq SigPreimage]
    (sp : SigPreimage) (cache : List (SigPreimage × RawDigest))
    (cont : RawDigest → List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest)
    (n : Nat)
    (h1 : ∀ z, cache.lookup sp = some z → (cont z cache).Depth n)
    (h2 : cache.lookup sp = none → ∀ z, (cont z ((sp, z) :: cache)).Depth n) :
    (querySig sp cache cont).Depth (n + 1) := by
  unfold querySig
  cases hl : cache.lookup sp with
  | some z => exact evalTree_depth_mono (Nat.le_succ n) (h1 z hl)
  | none => exact h2 hl

private theorem querySigList_fresh [DecidableEq SigPreimage]
    (sps : List SigPreimage) (cache : List (SigPreimage × RawDigest))
    (cont : List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest)
    (hcont : ∀ cache', (cont cache').Fresh (cache'.map Prod.fst)) :
    (querySigList sps cache cont).Fresh (cache.map Prod.fst) := by
  induction sps generalizing cache with
  | nil => exact hcont cache
  | cons sp rest ih =>
    exact querySig_fresh sp cache _ (fun _ _ => ih cache) (fun _ z => ih ((sp, z) :: cache))

private theorem querySigList_depth [DecidableEq SigPreimage]
    (sps : List SigPreimage) (cache : List (SigPreimage × RawDigest))
    (cont : List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest)
    (n : Nat) (hcont : ∀ cache', (cont cache').Depth n) :
    (querySigList sps cache cont).Depth (sps.length + n) := by
  induction sps generalizing cache with
  | nil => simpa [querySigList] using hcont cache
  | cons sp rest ih =>
    simp only [List.length_cons]
    have heq : rest.length + 1 + n = (rest.length + n) + 1 := by omega
    rw [heq]
    exact querySig_depth sp cache _ (rest.length + n)
      (fun _ _ => ih cache) (fun _ z => ih ((sp, z) :: cache))

private theorem buildSigStrat_fresh {α : Type} [DecidableEq SigPreimage]
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
    (seen : List HashOut) (cache : List (SigPreimage × RawDigest))
    (cont : α × List Seed × List OutPreimage × List (SigPreimage × List HashOut) × List HashOut →
      List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest)
    (hcont : ∀ r cache', (cont r cache').Fresh (cache'.map Prod.fst)) :
    (buildSigStrat H HkdfSalt HkdfMask Hout cont st seen cache).Fresh (cache.map Prod.fst) := by
  induction st generalizing seen cache cont with
  | done out => exact hcont _ cache
  | hash x next ih => exact ih (H x) seen cache cont hcont
  | kdfSalt sd idx next ih =>
    exact ih (HkdfSalt (sd, idx)) seen cache _ fun r cache' => hcont _ cache'
  | kdfMask sd idx next ih =>
    exact ih (HkdfMask (sd, idx)) seen cache _ fun r cache' => hcont _ cache'
  | hashOut p next ih =>
    exact ih (Hout p) (Hout p :: seen) cache _ fun r cache' => hcont _ cache'
  | hashSig sp next ih =>
    exact querySig_fresh sp cache _
      (fun z _ => ih z seen cache _ fun r cache' => hcont _ cache')
      (fun _ z => ih z seen ((sp, z) :: cache) _ fun r cache' => hcont _ cache')

private theorem buildSigStrat_depth {α : Type} [DecidableEq SigPreimage]
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (leaf : α → Nat → Prop)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
    (q extra : Nat) (hSig : st.SigWithin leaf q)
    (seen : List HashOut) (cache : List (SigPreimage × RawDigest))
    (cont : α × List Seed × List OutPreimage × List (SigPreimage × List HashOut) × List HashOut →
      List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest)
    (hcont : ∀ r q' cache', leaf r.1 q' → (cont r cache').Depth (q' + extra)) :
    (buildSigStrat H HkdfSalt HkdfMask Hout cont st seen cache).Depth (q + extra) := by
  induction hSig generalizing seen cache cont with
  | done out q hl => exact hcont _ q cache hl
  | hash x next q _ ih => exact ih (H x) seen cache cont hcont
  | kdfSalt sd idx next q _ ih =>
    exact ih (HkdfSalt (sd, idx)) seen cache _ fun r q' cache' hl => hcont _ q' cache' hl
  | kdfMask sd idx next q _ ih =>
    exact ih (HkdfMask (sd, idx)) seen cache _ fun r q' cache' hl => hcont _ q' cache' hl
  | hashOut p next q _ ih =>
    exact ih (Hout p) (Hout p :: seen) cache _ fun r q' cache' hl => hcont _ q' cache' hl
  | hashSig sp next q _ ih =>
    have heq : q + 1 + extra = (q + extra) + 1 := by omega
    rw [heq]
    exact querySig_depth sp cache _ (q + extra)
      (fun z _ => ih z seen cache _ fun r q' cache' hl => hcont _ q' cache' hl)
      (fun _ z => ih z seen ((sp, z) :: cache) _ fun r q' cache' hl => hcont _ q' cache' hl)

private theorem querySig_eval_iff [DecidableEq SigPreimage]
    (Hsig : SigPreimage → RawDigest) (sp : SigPreimage)
    (cache : List (SigPreimage × RawDigest))
    (cont : RawDigest → List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest)
    (P : Prop)
    (hceq : SigCacheEq Hsig cache)
    (hcont : ∀ cache', SigCacheEq Hsig cache' →
      (∀ q ∈ cache.map Prod.fst, q ∈ cache'.map Prod.fst) →
      sp ∈ cache'.map Prod.fst →
      ((cont (Hsig sp) cache').eval Hsig ↔ P)) :
    (querySig sp cache cont).eval Hsig ↔ P := by
  unfold querySig
  cases hl : cache.lookup sp with
  | some z =>
    have hmem := mem_of_lookup_eq_some_gen hl
    have hz : Hsig sp = z := hceq sp z hmem
    rw [← hz]
    exact hcont cache hceq (fun _ h => h) (List.mem_map.mpr ⟨(sp, z), hmem, rfl⟩)
  | none =>
    simp only [EvalTree.eval]
    have hceq' : SigCacheEq Hsig ((sp, Hsig sp) :: cache) := by
      intro q z hmem
      rcases List.mem_cons.mp hmem with heq | hmem'
      · simp only [Prod.mk.injEq] at heq
        rw [heq.1, heq.2]
      · exact hceq q z hmem'
    exact hcont ((sp, Hsig sp) :: cache) hceq' (fun q hq => List.mem_cons_of_mem sp hq)
      List.mem_cons_self

private theorem querySigList_eval_iff [DecidableEq SigPreimage]
    (Hsig : SigPreimage → RawDigest) (sps : List SigPreimage)
    (cache : List (SigPreimage × RawDigest))
    (cont : List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest)
    (P : Prop)
    (hceq : SigCacheEq Hsig cache)
    (hcont : ∀ cache', SigCacheEq Hsig cache' →
      (∀ q ∈ cache.map Prod.fst, q ∈ cache'.map Prod.fst) →
      (∀ sp ∈ sps, sp ∈ cache'.map Prod.fst) →
      ((cont cache').eval Hsig ↔ P)) :
    (querySigList sps cache cont).eval Hsig ↔ P := by
  induction sps generalizing cache with
  | nil => exact hcont cache hceq (fun _ h => h) (fun _ h => by simp at h)
  | cons sp rest ih =>
    refine querySig_eval_iff Hsig sp cache _ P hceq fun cache₁ hceq₁ hsub₁ hsp₁ => ?_
    refine ih cache₁ hceq₁ fun cache₂ hceq₂ hsub₂ hrest₂ => ?_
    refine hcont cache₂ hceq₂ (fun q hq => hsub₂ q (hsub₁ q hq)) fun q hq => ?_
    rcases List.mem_cons.mp hq with hqp | hq'
    · rw [hqp]; exact hsub₂ sp hsp₁
    · exact hrest₂ q hq'

private theorem buildSigStrat_eval_iff {α : Type} [DecidableEq SigPreimage]
    (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
    (seen : List HashOut) (cache : List (SigPreimage × RawDigest))
    (cont : α × List Seed × List OutPreimage × List (SigPreimage × List HashOut) × List HashOut →
      List (SigPreimage × RawDigest) → EvalTree SigPreimage RawDigest)
    (P : Prop)
    (hceq : SigCacheEq o.Hsig cache)
    (hcont : ∀ cache', SigCacheEq o.Hsig cache' →
      (∀ q ∈ cache.map Prod.fst, q ∈ cache'.map Prod.fst) →
      (∀ x ∈ (st.trace o seen).2.2.2.1, x.1 ∈ cache'.map Prod.fst) →
      ((cont (st.trace o seen) cache').eval o.Hsig ↔ P)) :
    (buildSigStrat o.H o.HkdfSalt o.HkdfMask o.Hout cont st seen cache).eval o.Hsig ↔ P := by
  induction st generalizing seen cache cont with
  | done out => exact hcont cache hceq (fun _ h => h) (fun _ h => by simp [Layer2Strategy.trace] at h)
  | hash x next ih => exact ih (o.H x) seen cache cont hceq hcont
  | kdfSalt sd idx next ih =>
    exact ih (o.HkdfSalt (sd, idx)) seen cache _ hceq fun cache' hceq' hsub hcov =>
      hcont cache' hceq' hsub hcov
  | kdfMask sd idx next ih =>
    exact ih (o.HkdfMask (sd, idx)) seen cache _ hceq fun cache' hceq' hsub hcov =>
      hcont cache' hceq' hsub hcov
  | hashOut p next ih =>
    exact ih (o.Hout p) (o.Hout p :: seen) cache _ hceq fun cache' hceq' hsub hcov =>
      hcont cache' hceq' hsub hcov
  | hashSig sp next ih =>
    refine querySig_eval_iff o.Hsig sp cache _ P hceq fun cache₁ hceq₁ hsub₁ hsp₁ => ?_
    exact ih (o.Hsig sp) seen cache₁ _ hceq₁ fun cache' hceq' hsub' hcov' =>
      hcont cache' hceq' (fun q hq => hsub' q (hsub₁ q hq)) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hsub' sp hsp₁
        · exact hcov' x hx')

private theorem chalFromCache_eq {d : Nat} [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    (s₀ : Scalar)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (Hout : OutPreimage → HashOut) (Hsig : SigPreimage → RawDigest)
    (cache : List (SigPreimage × RawDigest)) (hceq : SigCacheEq Hsig cache)
    (ls : List (M × (S × L)))
    (hcov : ∀ sp ∈ sigPreimagesOf enc Hout ls, sp ∈ cache.map Prod.fst)
    (l : M × (S × L)) (hl : l ∈ ls) :
    chalFromCache s₀ enc red Hout cache l = layer2Chal enc red Hout Hsig l := by
  funext i
  dsimp only [chalFromCache, layer2Chal]
  set sp := enc.encodeSig (i, Hout (enc.encodeOut (l.1, l.2.1)), l.2.2)
  have hmem : sp ∈ cache.map Prod.fst := by
    refine hcov sp ?_
    unfold sigPreimagesOf
    rw [List.mem_flatMap]
    refine ⟨l, hl, ?_⟩
    rw [List.mem_map]
    exact ⟨i, List.mem_finRange i, rfl⟩
  cases hlook : cache.lookup sp with
  | none => exact absurd hmem (not_mem_fst_of_lookup_eq_none_gen hlook)
  | some z =>
    rw [← hceq sp z (mem_of_lookup_eq_some_gen hlook)]

private theorem trace_result_indep_seen {α : Type}
    (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
    (s₁ s₂ : List HashOut) :
    (st.trace o s₁).1 = (st.trace o s₂).1 := by
  induction st generalizing s₁ s₂ with
  | done out => rfl
  | hash x next ih => exact ih (o.H x) s₁ s₂
  | kdfSalt sd idx next ih => exact ih (o.HkdfSalt (sd, idx)) s₁ s₂
  | kdfMask sd idx next ih => exact ih (o.HkdfMask (sd, idx)) s₁ s₂
  | hashOut p next ih => exact ih (o.Hout p) _ _
  | hashSig sp next ih => exact ih (o.Hsig sp) s₁ s₂

/-- Full Layer-2 scalar-reduction hybrid for fixed `(H, HkdfSalt, HkdfMask, Hout, k, a, seed)`:
    replaces `Hsig ← $ᵗ (SigPreimage → RawDigest)` with `fun sp => red.lift (Hfib sp) (HsigS sp)`
    at additive cost `(budget.qSig + d * spec.tries + d) * red.bias`. -/
private def hsigFromCache [DecidableEq SigPreimage]
    (d₀ : RawDigest) (cache : List (SigPreimage × RawDigest)) (sp : SigPreimage) : RawDigest :=
  (cache.lookup sp).getD d₀

private theorem hsigFromCache_eq [DecidableEq SigPreimage]
    (d₀ : RawDigest) (Hsig : SigPreimage → RawDigest)
    (cache : List (SigPreimage × RawDigest)) (hceq : SigCacheEq Hsig cache)
    (sp : SigPreimage) (hmem : sp ∈ cache.map Prod.fst) :
    hsigFromCache d₀ cache sp = Hsig sp := by
  unfold hsigFromCache
  cases hlu : cache.lookup sp with
  | none =>
    exact absurd hmem (not_mem_fst_of_lookup_eq_none_gen hlu)
  | some d =>
    simpa only [Option.getD_some] using (hceq sp d (mem_of_lookup_eq_some_gen hlu)).symm

private theorem scalar_reduction_hybrid {d : Nat}
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (checkSig : (SigPreimage → RawDigest) → Option ((S × L) × G) →
      P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (rule : WinRule M (S × L) G)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut) (k : K) (seed : Seed)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (qSig : Nat) (hSigOK : a.SigWithin Layer2Move.SigWithin qSig)
    (hcheckSig : ∀ (Hsig₁ Hsig₂ : SigPreimage → RawDigest),
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt, HkdfMask, Hout, Hsig := Hsig₁ }
      match a.trace o [] with
      | ⟨.output m ρ g, _, _, sig1, _⟩ =>
        (∀ x ∈ sig1, Hsig₁ x.1 = Hsig₂ x.1) →
        checkSig Hsig₁ none (c.base.pk k) (m, ρ) (layer2Chal enc red Hout Hsig₁ (m, ρ)) g =
        checkSig Hsig₂ none (c.base.pk k) (m, ρ) (layer2Chal enc red Hout Hsig₁ (m, ρ)) g
      | ⟨.request m next, _, _, sig1, seen1⟩ =>
        let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
        let μs : Fin E → L := fun e => HkdfMask (seed, embedIdx e)
        let rep := spec.sign H (layer2Chal enc red Hout Hsig₁) k m ss μs
        let tr2 := (next rep).trace o seen1
        (∀ x ∈ sig1 ++ tr2.2.2.2.1, Hsig₁ x.1 = Hsig₂ x.1) →
        checkSig Hsig₁ rep (c.base.pk k) (tr2.1.1, tr2.1.2.1)
          (layer2Chal enc red Hout Hsig₁ (tr2.1.1, tr2.1.2.1)) tr2.1.2.2 =
        checkSig Hsig₂ rep (c.base.pk k) (tr2.1.1, tr2.1.2.1)
          (layer2Chal enc red Hout Hsig₁ (tr2.1.1, tr2.1.2.1)) tr2.1.2.2) :
    let l2Event (Hsig : SigPreimage → RawDigest) : Prop :=
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt, HkdfMask, Hout, Hsig }
      let chal := layer2Chal enc red Hout Hsig
      let tr := genTranscript enc red spec embedIdx o k seed a
      let win :=
        match a.run o with
        | .output m ρ g => verifyWith c (checkSig Hsig none) H chal (c.base.pk k) m ρ g = true
        | .request m next =>
          let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
          let μs : Fin E → L := fun e => HkdfMask (seed, embedIdx e)
          let rep := spec.sign H chal k m ss μs
          let out := (next rep).run o
          rule m rep out ∧ verifyWith c (checkSig Hsig rep) H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true
      win ∧ ¬ (badHashTranscript enc Hout tr.2.1 tr.2.2 ∨ badSeedHit seed tr.1)
    Pr{let Hsig ← $ᵗ (SigPreimage → RawDigest)}[l2Event Hsig] ≤
      Pr{let Hfib ← $ᵗ (SigPreimage → red.Fiber)
         let HsigS ← $ᵗ (SigPreimage → Scalar)}[
        l2Event (fun sp => red.lift (Hfib sp) (HsigS sp))] +
      ((qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias := by
  classical
  dsimp only
  have hneS : Nonempty Scalar := SampleableType.nonempty Scalar
  let s₀ : Scalar := Classical.choice hneS
  let d₀ : RawDigest := Classical.choice (SampleableType.nonempty RawDigest)
  let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
  let μs : Fin E → L := fun e => HkdfMask (seed, embedIdx e)
  -- Build the adaptive `EvalTree` evaluating `l2Event` using at most `qSig + d * spec.tries + d`
  -- distinct `Hsig` reads!
  let tree : EvalTree SigPreimage RawDigest :=
    buildSigStrat H HkdfSalt HkdfMask Hout
      (fun ⟨mv, kdf1, out1, sig1, seen1⟩ cache1 =>
        match mv with
        | .output m ρ g =>
          querySigList (sigPreimagesOf enc Hout [(m, ρ)]) cache1 fun cache2 =>
            let chalC := chalFromCache s₀ enc red Hout cache2
            let allOut := out1 ++ [enc.encodeOut (m, ρ.1)]
            .done (verifyWith c (checkSig (hsigFromCache d₀ cache2) none) H chalC (c.base.pk k) m ρ g = true ∧
              ¬ (badHashTranscript enc Hout allOut sig1 ∨ badSeedHit seed kdf1))
        | .request m next =>
          let honestLabels := (spec.labelsOf ss μs).map (m, ·)
          querySigList (sigPreimagesOf enc Hout honestLabels) cache1 fun cache2 =>
            let chalH := chalFromCache s₀ enc red Hout cache2
            let rep := spec.sign H chalH k m ss μs
            buildSigStrat H HkdfSalt HkdfMask Hout
              (fun ⟨out, kdf2, out2, sig2, _⟩ cache3 =>
                querySigList (sigPreimagesOf enc Hout [(out.1, out.2.1)]) cache3 fun cache4 =>
                  let chalF := chalFromCache s₀ enc red Hout cache4
                  let honestOut := List.ofFn (fun e : Fin E => enc.encodeOut (m, spec.saltOf ss e))
                  let allOut := out1 ++ honestOut ++ out2 ++ [enc.encodeOut (out.1, out.2.1.1)]
                  .done ((rule m rep out ∧
                      verifyWith c (checkSig (hsigFromCache d₀ cache4) rep) H chalF (c.base.pk k) out.1 out.2.1 out.2.2 = true) ∧
                    ¬ (badHashTranscript enc Hout allOut (sig1 ++ sig2) ∨
                       badSeedHit seed (kdf1 ++ kdf2))))
              (next rep) seen1 cache2)
      a [] []
  have hfresh : tree.Fresh [] := by
    refine buildSigStrat_fresh H HkdfSalt HkdfMask Hout a [] [] _ fun r cache1 => ?_
    rcases r with ⟨mv, kdf1, out1, sig1, seen1⟩
    cases mv with
    | output m ρ g =>
      exact querySigList_fresh _ cache1 _ fun _ => trivial
    | request m next =>
      refine querySigList_fresh _ cache1 _ fun cache2 => ?_
      refine buildSigStrat_fresh H HkdfSalt HkdfMask Hout _ seen1 cache2 _ fun r2 cache3 => ?_
      exact querySigList_fresh _ cache3 _ fun _ => trivial
  have hdepth : tree.Depth (qSig + (d * spec.tries + d)) := by
    refine buildSigStrat_depth H HkdfSalt HkdfMask Hout Layer2Move.SigWithin a qSig
      (d * spec.tries + d) hSigOK [] [] _ fun r q' cache1 hmv => ?_
    rcases r with ⟨mv, kdf1, out1, sig1, seen1⟩
    cases mv with
    | output m ρ g =>
      have hlen : (sigPreimagesOf enc Hout [(m, ρ)]).length = d := by
        rw [sigPreimagesOf_length]; simp
      have hd := querySigList_depth (sigPreimagesOf enc Hout [(m, ρ)]) cache1
        (fun cache2 =>
          let chalC := chalFromCache s₀ enc red Hout cache2
          let allOut := out1 ++ [enc.encodeOut (m, ρ.1)]
          .done (verifyWith c (checkSig (hsigFromCache d₀ cache2) none) H chalC (c.base.pk k) m ρ g = true ∧
            ¬ (badHashTranscript enc Hout allOut sig1 ∨ badSeedHit seed kdf1)))
        0 (fun _ => trivial)
      rw [hlen] at hd
      exact evalTree_depth_mono (by omega : d + 0 ≤ q' + (d * spec.tries + d)) hd
    | request m next =>
      have hlenH : (sigPreimagesOf enc Hout ((spec.labelsOf ss μs).map (m, ·))).length =
          d * spec.tries := by
        rw [sigPreimagesOf_length, List.length_map, spec.labelsOf_length, mul_comm]
      have hd := querySigList_depth (sigPreimagesOf enc Hout ((spec.labelsOf ss μs).map (m, ·)))
        cache1
        (fun cache2 =>
          let chalH := chalFromCache s₀ enc red Hout cache2
          let rep := spec.sign H chalH k m ss μs
          buildSigStrat H HkdfSalt HkdfMask Hout
            (fun ⟨out, kdf2, out2, sig2, _⟩ cache3 =>
              querySigList (sigPreimagesOf enc Hout [(out.1, out.2.1)]) cache3 fun cache4 =>
                let chalF := chalFromCache s₀ enc red Hout cache4
                let honestOut := List.ofFn (fun e : Fin E => enc.encodeOut (m, spec.saltOf ss e))
                let allOut := out1 ++ honestOut ++ out2 ++ [enc.encodeOut (out.1, out.2.1.1)]
                .done ((rule m rep out ∧
                    verifyWith c (checkSig (hsigFromCache d₀ cache4) rep) H chalF (c.base.pk k) out.1 out.2.1 out.2.2 = true) ∧
                  ¬ (badHashTranscript enc Hout allOut (sig1 ++ sig2) ∨
                     badSeedHit seed (kdf1 ++ kdf2))))
            (next rep) seen1 cache2)
        (q' + d) (fun cache2 => by
          refine buildSigStrat_depth H HkdfSalt HkdfMask Hout (fun _ _ => True) _ q' d
            (hmv _) seen1 cache2 _ fun r2 q'' cache3 _ => ?_
          have hlenF : (sigPreimagesOf enc Hout [(r2.1.1, r2.1.2.1)]).length = d := by
            rw [sigPreimagesOf_length]; simp
          have hdF := querySigList_depth (sigPreimagesOf enc Hout [(r2.1.1, r2.1.2.1)])
            cache3
            (fun cache4 =>
              let chalF := chalFromCache s₀ enc red Hout cache4
              let honestOut := List.ofFn (fun e : Fin E => enc.encodeOut (m, spec.saltOf ss e))
              let allOut := out1 ++ honestOut ++ r2.2.2.1 ++ [enc.encodeOut (r2.1.1, r2.1.2.1.1)]
              .done ((rule m (spec.sign H (chalFromCache s₀ enc red Hout cache2) k m ss μs) r2.1 ∧
                  verifyWith c (checkSig (hsigFromCache d₀ cache4)
                    (spec.sign H (chalFromCache s₀ enc red Hout cache2) k m ss μs))
                    H chalF (c.base.pk k) r2.1.1 r2.1.2.1 r2.1.2.2 = true) ∧
                ¬ (badHashTranscript enc Hout allOut (sig1 ++ r2.2.2.2.1) ∨
                   badSeedHit seed (kdf1 ++ r2.2.1))))
            0 (fun _ => trivial)
          rw [hlenF] at hdF
          exact evalTree_depth_mono (by omega : d + 0 ≤ q'' + d) hdF)
      rw [hlenH] at hd
      exact evalTree_depth_mono (by omega : d * spec.tries + (q' + d) ≤ q' + (d * spec.tries + d)) hd
  have heval_iff : ∀ Hsig : SigPreimage → RawDigest,
      tree.eval Hsig ↔
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt, HkdfMask, Hout, Hsig }
        let chal := layer2Chal enc red Hout Hsig
        let tr := genTranscript enc red spec embedIdx o k seed a
        let win :=
          match a.run o with
          | .output m ρ g => verifyWith c (checkSig Hsig none) H chal (c.base.pk k) m ρ g = true
          | .request m next =>
            let rep := spec.sign H chal k m ss μs
            let out := (next rep).run o
            rule m rep out ∧ verifyWith c (checkSig Hsig rep) H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true
        win ∧ ¬ (badHashTranscript enc Hout tr.2.1 tr.2.2 ∨ badSeedHit seed tr.1) := by
    intro Hsig
    let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
      { H, HkdfSalt, HkdfMask, Hout, Hsig }
    refine buildSigStrat_eval_iff o a [] [] _ _ (fun _ _ h => by simp at h)
      fun cache1 hceq1 _ hsig1_cov => ?_
    rcases htr1 : a.trace o [] with ⟨mv, kdf1, out1, sig1, seen1⟩
    rw [htr1] at hsig1_cov
    dsimp only at hsig1_cov
    have hrun1 : a.run o = mv := by simp [Layer2Strategy.run, htr1]
    cases mv with
    | output m ρ g =>
      refine querySigList_eval_iff Hsig _ cache1 _ _ hceq1 fun cache2 hceq2 hsub2 hcov2 => ?_
      have hch : chalFromCache s₀ enc red Hout cache2 (m, ρ) =
          layer2Chal enc red Hout Hsig (m, ρ) :=
        chalFromCache_eq s₀ enc red Hout Hsig cache2 hceq2 [(m, ρ)] hcov2 (m, ρ)
          List.mem_cons_self
      have hchk : checkSig (hsigFromCache d₀ cache2) none (c.base.pk k) (m, ρ)
            (layer2Chal enc red Hout Hsig (m, ρ)) g =
          checkSig Hsig none (c.base.pk k) (m, ρ) (layer2Chal enc red Hout Hsig (m, ρ)) g := by
        have h := hcheckSig Hsig (hsigFromCache d₀ cache2)
        dsimp only at h
        rw [htr1] at h
        exact (h fun x hx => (hsigFromCache_eq d₀ Hsig cache2 hceq2 x.1 (hsub2 x.1 (hsig1_cov x hx))).symm).symm
      simp only [EvalTree.eval, hrun1, genTranscript, htr1, verifyWith, hch, hchk, o]
    | request m next =>
      refine querySigList_eval_iff Hsig _ cache1 _ _ hceq1 fun cache2 hceq2 hsub2 hcov2 => ?_
      have hrep :
          spec.sign H (chalFromCache s₀ enc red Hout cache2) k m ss μs =
          spec.sign H (layer2Chal enc red Hout Hsig) k m ss μs := by
        refine spec.congr_labels H _ _ k m ss μs fun ρ hρ => ?_
        exact chalFromCache_eq s₀ enc red Hout Hsig cache2 hceq2
          ((spec.labelsOf ss μs).map (m, ·)) hcov2 (m, ρ) (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)
      dsimp only
      rw [hrep]
      set rep := spec.sign H (layer2Chal enc red Hout Hsig) k m ss μs
      refine buildSigStrat_eval_iff o (next rep) seen1 cache2 _ _ hceq2
        fun cache3 hceq3 hsub3 hsig2_cov => ?_
      rcases htr2 : (next rep).trace o seen1 with ⟨out, kdf2, out2, sig2, seen2⟩
      rw [htr2] at hsig2_cov
      dsimp only at hsig2_cov
      have hrun2 : (next rep).run o = out := by
        have h := trace_result_indep_seen o (next rep) [] seen1
        simp only [Layer2Strategy.run, h, htr2]
      refine querySigList_eval_iff Hsig _ cache3 _ _ hceq3 fun cache4 hceq4 hsub4 hcov4 => ?_
      have hch : chalFromCache s₀ enc red Hout cache4 (out.1, out.2.1) =
          layer2Chal enc red Hout Hsig (out.1, out.2.1) :=
        chalFromCache_eq s₀ enc red Hout Hsig cache4 hceq4 [(out.1, out.2.1)] hcov4
          (out.1, out.2.1) List.mem_cons_self
      have hchk : checkSig (hsigFromCache d₀ cache4) rep (c.base.pk k) (out.1, out.2.1)
            (layer2Chal enc red Hout Hsig (out.1, out.2.1)) out.2.2 =
          checkSig Hsig rep (c.base.pk k) (out.1, out.2.1)
            (layer2Chal enc red Hout Hsig (out.1, out.2.1)) out.2.2 := by
        have h := hcheckSig Hsig (hsigFromCache d₀ cache4)
        dsimp only at h
        rw [htr1] at h
        dsimp only at h
        have h' : checkSig Hsig rep (c.base.pk k) (out.1, out.2.1)
              (layer2Chal enc red Hout Hsig (out.1, out.2.1)) out.2.2 =
            checkSig (hsigFromCache d₀ cache4) rep (c.base.pk k) (out.1, out.2.1)
              (layer2Chal enc red Hout Hsig (out.1, out.2.1)) out.2.2 := by
          have hrepEq : spec.sign H (layer2Chal enc red Hout Hsig) k m
              (fun e => HkdfSalt (seed, embedIdx e)) (fun e => HkdfMask (seed, embedIdx e)) = rep := rfl
          rw [hrepEq, htr2] at h
          exact h fun x hx => by
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact (hsigFromCache_eq d₀ Hsig cache4 hceq4 x.1
                (hsub4 x.1 (hsub3 x.1 (hsub2 x.1 (hsig1_cov x hx1))))).symm
            · exact (hsigFromCache_eq d₀ Hsig cache4 hceq4 x.1
                (hsub4 x.1 (hsig2_cov x hx2))).symm
        exact h'.symm
      simp only [EvalTree.eval, hrun1, hrun2, genTranscript, htr1, htr2, verifyWith, hch, hchk,
        o, ss, μs, rep]
  have h1 := prEvent_iff ($ᵗ (SigPreimage → RawDigest)) _ (fun Hsig => tree.eval Hsig)
    (fun Hsig => (heval_iff Hsig).symm)
  have h2 := prEvent_bind_congr' ($ᵗ (SigPreimage → red.Fiber))
    (fun Hfib => (fun HsigS => tree.eval (fun sp => red.lift (Hfib sp) (HsigS sp))) <$>
      ($ᵗ (SigPreimage → Scalar)))
    _ (fun Hfib => prEvent_iff ($ᵗ (SigPreimage → Scalar)) _ _ fun HsigS =>
      heval_iff (fun sp => red.lift (Hfib sp) (HsigS sp)))
  rw [h1]
  have hmain := evalTree_reduction_le red tree [] (qSig + (d * spec.tries + d)) hfresh hdepth
  have hadd : qSig + (d * spec.tries + d) = qSig + d * spec.tries + d := by omega
  rw [hadd] at hmain
  simpa only [prEvent_norm, h2] using hmain

/-! ### 4. Translated Layer-1 adversary and budget preservation -/

/-- Monotonicity of `Strategy.Within` in the query budget. -/
theorem strategy_within_mono {W α : Type}
    {leaf : α → Nat → Prop} (hleaf : ∀ out q₁ q₂, q₁ ≤ q₂ → leaf out q₁ → leaf out q₂) :
    ∀ {s : Strategy X V (M × (S × L)) W α} {q₁ q₂ : Nat},
      q₁ ≤ q₂ → s.Within leaf q₁ → s.Within leaf q₂ := by
  intro s q₁ q₂ hle hw
  induction hw generalizing q₂ with
  | done out q hl => exact Strategy.Within.done out q₂ (hleaf out q q₂ hle hl)
  | chal l next q _ ih =>
    obtain ⟨q₂', rfl⟩ : ∃ q₂', q₂ = q₂' + 1 := ⟨q₂ - 1, by omega⟩
    exact Strategy.Within.chal l next q₂' fun w => ih w (by omega)
  | hash x next q _ ih =>
    exact Strategy.Within.hash x next q₂ fun v => ih v hle

/-- Deterministic translation of a Layer-2 strategy into a Layer-1 strategy over vector
    challenges `Fin d → Scalar`.

    Holds sampled `(HkdfSalt, HkdfMask, Hout, Hfib, HsigS)` tables. When the Layer-2
    adversary makes an individual `Hsig sp` query with `sp = enc.encodeSig (i, h, lt')`
    and `(h, m', s')` was already observed via `Hout`, it forwards to ONE Layer-1
    vector query `.chal (m', (s', lt'))`, extracts component `w i : Scalar`, lifts it
    back to `red.lift (Hfib sp) (w i) : RawDigest`, and passes that raw digest to `next`.
    Thus `qSig` individual component `Hsig` calls produce at most `qSig` Layer-1 `chal`
    queries. -/
noncomputable def translateStrat {d : Nat} {α β : Type}
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (Hfib : SigPreimage → red.Fiber) (HsigS : SigPreimage → Scalar)
    (leaf : α → List (HashOut × M × S) → β) :
    List (HashOut × M × S) →
    Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α →
    Strategy X V (M × (S × L)) (Fin d → Scalar) β
  | seenOut, .done out => .done (leaf out seenOut)
  | seenOut, .hash x next => .hash x fun v =>
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leaf seenOut (next v)
  | seenOut, .kdfSalt sd idx next =>
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leaf seenOut
        (next (HkdfSalt (sd, idx)))
  | seenOut, .kdfMask sd idx next =>
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leaf seenOut
        (next (HkdfMask (sd, idx)))
  | seenOut, .hashOut p next =>
      open Classical in
      let h := Hout p
      let seenOut' :=
        if hms : ∃ ms : M × S, enc.encodeOut ms = p then
          (h, hms.choose.1, hms.choose.2) :: seenOut
        else seenOut
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leaf seenOut' (next h)
  | seenOut, .hashSig sp next =>
      open Classical in
      if hq : ∃ (i : Fin d) (h : HashOut) (lt' : L) (m' : M) (s' : S),
          enc.encodeSig (i, h, lt') = sp ∧ (h, m', s') ∈ seenOut then
        let i := hq.choose
        let lt' := hq.choose_spec.choose_spec.choose
        let m' := hq.choose_spec.choose_spec.choose_spec.choose
        let s' := hq.choose_spec.choose_spec.choose_spec.choose_spec.choose
        .chal (m', (s', lt')) fun w =>
          translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leaf seenOut
            (next (red.lift (Hfib sp) (w i)))
      else
        translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leaf seenOut
          (next (red.lift (Hfib sp) (HsigS sp)))

noncomputable def translateTree {d : Nat}
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (Hfib : SigPreimage → red.Fiber) (HsigS : SigPreimage → Scalar)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    Tree X V M (S × L) (Fin d → Scalar) G :=
  translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS
    (fun mv seenOut =>
      match mv with
      | .output m ρ g => .output m ρ g
      | .request m next =>
        .request m fun rep =>
          translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS (fun out _ => out)
            seenOut (next rep))
    [] a

private noncomputable def translateAdversary {d : Nat}
    [Fintype Seed] [DecidableEq Seed] [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    Adversary X V P M (S × L) (Fin d → Scalar) G := fun p => do
  let a ← adv p
  let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
  let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
  let Hout ← $ᵗ (OutPreimage → HashOut)
  let Hfib ← $ᵗ (SigPreimage → red.Fiber)
  let HsigS ← $ᵗ (SigPreimage → Scalar)
  return translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS a

theorem translateStrat_within {d : Nat} {α β : Type}
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (Hfib : SigPreimage → red.Fiber) (HsigS : SigPreimage → Scalar)
    (leaf : α → List (HashOut × M × S) → β)
    (leafL2 : α → Nat → Prop) (leafL1 : β → Nat → Prop)
    (hmono : ∀ out q₁ q₂, q₁ ≤ q₂ → leafL1 out q₁ → leafL1 out q₂)
    (hleaf : ∀ out seenOut q, leafL2 out q → leafL1 (leaf out seenOut) q)
    {st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α}
    {q : Nat} (h : st.SigWithin leafL2 q) (seenOut : List (HashOut × M × S)) :
    (translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leaf seenOut st).Within leafL1 q := by
  induction h generalizing seenOut with
  | done out q hl =>
    exact Strategy.Within.done _ q (hleaf out seenOut q hl)
  | hash x next q _ ih =>
    exact Strategy.Within.hash x _ q fun v => ih v seenOut
  | kdfSalt sd idx next q _ ih =>
    exact ih (HkdfSalt (sd, idx)) seenOut
  | kdfMask sd idx next q _ ih =>
    exact ih (HkdfMask (sd, idx)) seenOut
  | hashOut p next q _ ih =>
    exact ih (Hout p) _
  | hashSig sp next q _ ih =>
    classical
    unfold translateStrat
    split_ifs with hq
    · exact Strategy.Within.chal _ _ q fun w => ih (red.lift (Hfib sp) (w hq.choose)) seenOut
    · exact strategy_within_mono hmono (Nat.le_succ q) (ih (red.lift (Hfib sp) (HsigS sp)) seenOut)

theorem translateStrat_hashWithin {d : Nat} {α β : Type}
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (Hfib : SigPreimage → red.Fiber) (HsigS : SigPreimage → Scalar)
    (leaf : α → List (HashOut × M × S) → β)
    (leafL2 : α → Nat → Prop) (leafL1 : β → Nat → Prop)
    (hleaf : ∀ out seenOut q, leafL2 out q → leafL1 (leaf out seenOut) q)
    {st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α}
    {q : Nat} (h : st.HashWithin leafL2 q) (seenOut : List (HashOut × M × S)) :
    (translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leaf seenOut st).HashWithin leafL1 q := by
  induction h generalizing seenOut with
  | done out q hl =>
    exact Strategy.HashWithin.done _ q (hleaf out seenOut q hl)
  | hash x next q _ ih =>
    exact Strategy.HashWithin.hash x _ q fun v => ih v seenOut
  | kdfSalt sd idx next q _ ih =>
    exact ih (HkdfSalt (sd, idx)) seenOut
  | kdfMask sd idx next q _ ih =>
    exact ih (HkdfMask (sd, idx)) seenOut
  | hashOut p next q _ ih =>
    exact ih (Hout p) _
  | hashSig sp next q _ ih =>
    classical
    unfold translateStrat
    split_ifs with hq
    · exact Strategy.HashWithin.chal _ _ q fun w => ih (red.lift (Hfib sp) (w hq.choose)) seenOut
    · exact ih (red.lift (Hfib sp) (HsigS sp)) seenOut

theorem translateTree_within {d : Nat}
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (Hfib : SigPreimage → red.Fiber) (HsigS : SigPreimage → Scalar)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (qSig : Nat) (hsig : a.SigWithin Layer2Move.SigWithin qSig) :
    (translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS a).Within qSig := by
  have hmoveMono : ∀ (mv : Move X V M (S × L) (Fin d → Scalar) G) (q₁ q₂ : Nat),
      q₁ ≤ q₂ → Move.Within mv q₁ → Move.Within mv q₂ := by
    intro mv q₁ q₂ hle hmv
    cases mv with
    | output _ _ _ => trivial
    | request m next =>
      intro r
      exact strategy_within_mono (fun _ _ _ _ _ => trivial) hle (hmv r)
  refine translateStrat_within enc red HkdfSalt HkdfMask Hout Hfib HsigS _
    Layer2Move.SigWithin Move.Within hmoveMono ?_ hsig []
  intro mv seenOut q hmv
  cases mv with
  | output _ _ _ => trivial
  | request m next =>
    intro r
    exact translateStrat_within enc red HkdfSalt HkdfMask Hout Hfib HsigS _
      (fun _ _ => True) (fun _ _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (hmv r) seenOut

theorem translateTree_hashWithin {d : Nat}
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (Hfib : SigPreimage → red.Fiber) (HsigS : SigPreimage → Scalar)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (qH : Nat) (hhash : a.HashWithin Layer2Move.HashWithin qH) :
    (translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS a).HashWithin qH := by
  refine translateStrat_hashWithin enc red HkdfSalt HkdfMask Hout Hfib HsigS _
    Layer2Move.HashWithin Move.HashWithin ?_ hhash []
  intro mv seenOut q hmv
  cases mv with
  | output _ _ _ => trivial
  | request m next =>
    intro r
    exact translateStrat_hashWithin enc red HkdfSalt HkdfMask Hout Hfib HsigS _
      (fun _ _ => True) (fun _ _ => True) (fun _ _ _ _ => trivial) (hmv r) seenOut

private theorem translateAdversary_budgets {d : Nat}
    [Fintype Seed] [DecidableEq Seed] [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (budget : Layer2Budget)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (hb : Layer2BudgetOK adv budget) :
    ChalBudget (translateAdversary enc red adv) budget.qSig ∧
    HashBudget (translateAdversary enc red adv) budget.qH := by
  have hmoveMono : ∀ (mv : Move X V M (S × L) (Fin d → Scalar) G) (q₁ q₂ : Nat),
      q₁ ≤ q₂ → Move.Within mv q₁ → Move.Within mv q₂ := by
    intro mv q₁ q₂ hle hmv
    cases mv with
    | output _ _ _ => trivial
    | request m next =>
      intro r
      exact strategy_within_mono (fun _ _ _ _ _ => trivial) hle (hmv r)
  constructor
  · intro p t ht
    simp only [translateAdversary, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨a, ha, HkdfSalt, -, HkdfMask, -, Hout, -, Hfib, -, HsigS, -, rfl⟩ := ht
    have hsig := (hb p a ha).2.2.2
    refine translateStrat_within enc red HkdfSalt HkdfMask Hout Hfib HsigS _
      Layer2Move.SigWithin Move.Within hmoveMono ?_ hsig []
    intro mv seenOut q hmv
    cases mv with
    | output _ _ _ => trivial
    | request m next =>
      intro rep
      exact translateStrat_within enc red HkdfSalt HkdfMask Hout Hfib HsigS _
        (fun _ _ => True) (fun _ _ => True) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ => trivial) (hmv rep) seenOut
  · intro p t ht
    simp only [translateAdversary, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨a, ha, HkdfSalt, -, HkdfMask, -, Hout, -, Hfib, -, HsigS, -, rfl⟩ := ht
    have hh := (hb p a ha).1
    refine translateStrat_hashWithin enc red HkdfSalt HkdfMask Hout Hfib HsigS _
      Layer2Move.HashWithin Move.HashWithin ?_ hh []
    intro mv seenOut q hmv
    cases mv with
    | output _ _ _ => trivial
    | request m next =>
      intro rep
      exact translateStrat_hashWithin enc red HkdfSalt HkdfMask Hout Hfib HsigS _
        (fun _ _ => True) (fun _ _ => True) (fun _ _ _ _ => trivial) (hmv rep) seenOut

/-! ### 5. KDF-row exchange and `prSeedHit` bound -/

/-- Involutive exchange of `(HkdfSalt, HkdfMask)` at `(seed, embedIdx ·)` with `(ss, μs)`. -/
private noncomputable def swapKdf [DecidableEq Seed] [DecidableEq KdfIdx] {E : Nat}
    (seed : Seed) (embedIdx : Fin E ↪ KdfIdx)
    (x : (Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (Fin E → S) × (Fin E → L)) :
    (Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (Fin E → S) × (Fin E → L) :=
  open Classical in
  let (HkdfSalt, HkdfMask, ss, μs) := x
  (fun p => if h : p.1 = seed ∧ ∃ e : Fin E, embedIdx e = p.2 then ss h.2.choose else HkdfSalt p,
   fun p => if h : p.1 = seed ∧ ∃ e : Fin E, embedIdx e = p.2 then μs h.2.choose else HkdfMask p,
   fun e => HkdfSalt (seed, embedIdx e),
   fun e => HkdfMask (seed, embedIdx e))

private theorem swapKdf_involutive [DecidableEq Seed] [DecidableEq KdfIdx] {E : Nat}
    (seed : Seed) (embedIdx : Fin E ↪ KdfIdx) :
    Function.Involutive (swapKdf (S := S) (L := L) seed embedIdx) := by
  classical
  rintro ⟨HkdfSalt, HkdfMask, ss, μs⟩
  refine Prod.ext (funext fun ⟨sd, idx⟩ => ?_)
    (Prod.ext (funext fun ⟨sd, idx⟩ => ?_)
      (Prod.ext (funext fun e => ?_) (funext fun e => ?_)))
  · dsimp only [swapKdf]
    split_ifs with h1
    · exact congrArg HkdfSalt (Prod.ext h1.1.symm h1.2.choose_spec)
    · rfl
  · dsimp only [swapKdf]
    split_ifs with h1
    · exact congrArg HkdfMask (Prod.ext h1.1.symm h1.2.choose_spec)
    · rfl
  · dsimp only [swapKdf]
    have h : seed = seed ∧ ∃ e' : Fin E, embedIdx e' = embedIdx e := ⟨rfl, e, rfl⟩
    rw [dite_eq_left h]
    exact congrArg ss (embedIdx.injective h.2.choose_spec)
  · dsimp only [swapKdf]
    have h : seed = seed ∧ ∃ e' : Fin E, embedIdx e' = embedIdx e := ⟨rfl, e, rfl⟩
    rw [dite_eq_left h]
    exact congrArg μs (embedIdx.injective h.2.choose_spec)

private theorem trace_congr_kdf {α : Type}
    (o₁ o₂ : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
    (hH : o₁.H = o₂.H) (hOut : o₁.Hout = o₂.Hout) (hSig : o₁.Hsig = o₂.Hsig)
    (seen : List HashOut)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
    (hkdf : ∀ sd ∈ (st.trace o₁ seen).2.1,
      (∀ idx, o₁.HkdfSalt (sd, idx) = o₂.HkdfSalt (sd, idx)) ∧
      (∀ idx, o₁.HkdfMask (sd, idx) = o₂.HkdfMask (sd, idx))) :
    st.trace o₁ seen = st.trace o₂ seen := by
  induction st generalizing seen with
  | done out => rfl
  | hash x next ih =>
    simp only [Layer2Strategy.trace] at hkdf ⊢
    rw [← hH]
    exact ih (o₁.H x) seen hkdf
  | kdfSalt sd idx next ih =>
    simp only [Layer2Strategy.trace] at hkdf ⊢
    have hsd := (hkdf sd List.mem_cons_self).1 idx
    rw [← hsd]
    have htail : ∀ sd' ∈ ((next (o₁.HkdfSalt (sd, idx))).trace o₁ seen).2.1,
        (∀ i, o₁.HkdfSalt (sd', i) = o₂.HkdfSalt (sd', i)) ∧
        (∀ i, o₁.HkdfMask (sd', i) = o₂.HkdfMask (sd', i)) :=
      fun sd' h' => hkdf sd' (List.mem_cons_of_mem sd h')
    rw [ih (o₁.HkdfSalt (sd, idx)) seen htail]
  | kdfMask sd idx next ih =>
    simp only [Layer2Strategy.trace] at hkdf ⊢
    have hsd := (hkdf sd List.mem_cons_self).2 idx
    rw [← hsd]
    have htail : ∀ sd' ∈ ((next (o₁.HkdfMask (sd, idx))).trace o₁ seen).2.1,
        (∀ i, o₁.HkdfSalt (sd', i) = o₂.HkdfSalt (sd', i)) ∧
        (∀ i, o₁.HkdfMask (sd', i) = o₂.HkdfMask (sd', i)) :=
      fun sd' h' => hkdf sd' (List.mem_cons_of_mem sd h')
    rw [ih (o₁.HkdfMask (sd, idx)) seen htail]
  | hashOut p next ih =>
    simp only [Layer2Strategy.trace] at hkdf ⊢
    rw [← hOut]
    rw [ih (o₁.Hout p) (o₁.Hout p :: seen) hkdf]
  | hashSig sp next ih =>
    simp only [Layer2Strategy.trace] at hkdf ⊢
    rw [← hSig]
    rw [ih (o₁.Hsig sp) seen hkdf]

private theorem kdfWithin_trace_length {α : Type}
    (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
    (leaf : α → Nat → Prop)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
    (q : Nat) (h : st.KdfWithin leaf q) (seen : List HashOut) :
    ∃ q', (st.trace o seen).2.1.length + q' = q ∧ leaf (st.trace o seen).1 q' := by
  induction h generalizing seen with
  | done out q hl => exact ⟨q, by simp [Layer2Strategy.trace], hl⟩
  | hash x next q _ ih => exact ih (o.H x) seen
  | kdfSalt sd idx next q _ ih =>
    obtain ⟨q', hlen, hl⟩ := ih (o.HkdfSalt (sd, idx)) seen
    rcases htr : (next (o.HkdfSalt (sd, idx))).trace o seen with ⟨res, ks, os, ss, s'⟩
    rw [htr] at hlen hl
    dsimp only at hlen hl
    exact ⟨q', by simp only [Layer2Strategy.trace, htr, List.length_cons]; omega,
      by simpa only [Layer2Strategy.trace, htr] using hl⟩
  | kdfMask sd idx next q _ ih =>
    obtain ⟨q', hlen, hl⟩ := ih (o.HkdfMask (sd, idx)) seen
    rcases htr : (next (o.HkdfMask (sd, idx))).trace o seen with ⟨res, ks, os, ss, s'⟩
    rw [htr] at hlen hl
    dsimp only at hlen hl
    exact ⟨q', by simp only [Layer2Strategy.trace, htr, List.length_cons]; omega,
      by simpa only [Layer2Strategy.trace, htr] using hl⟩
  | hashOut p next q _ ih => exact ih (o.Hout p) (o.Hout p :: seen)
  | hashSig sp next q _ ih => exact ih (o.Hsig sp) seen

/-- Pointwise fixed-`(H, k, a)` seed-hit upper bound: `≤ qKdf / |Seed|`. -/
theorem prSeedHitFixed_le {d : Nat}
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (_c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (H : X → V) (k : K)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (qKdf : Nat) (hkdf_ok : a.KdfWithin Layer2Move.KdfWithin qKdf) :
    Pr{let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                      (OutPreimage → HashOut) × (SigPreimage → RawDigest) × Seed)}[
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
      badSeedHit rest.2.2.2.2 (genTranscript enc red spec embedIdx o k rest.2.2.2.2 a).1] ≤
      (qKdf : ℝ≥0∞) / Fintype.card Seed := by
  classical
  let e : ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
           (OutPreimage → HashOut) × (SigPreimage → RawDigest) × Seed) ≃
          ((OutPreimage → HashOut) × (SigPreimage → RawDigest)) ×
          (Seed × ((Seed × KdfIdx → S) × (Seed × KdfIdx → L))) :=
    { toFun := fun x => ((x.2.2.1, x.2.2.2.1), (x.2.2.2.2, (x.1, x.2.1)))
      invFun := fun y => (y.2.2.1, y.2.2.2, y.1.1, y.1.2, y.2.1)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
  refine le_of_eq_of_le (SampleableType.prEvent_uniformSample_equiv e
    (fun y =>
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt := y.2.2.1, HkdfMask := y.2.2.2, Hout := y.1.1, Hsig := y.1.2 }
      badSeedHit y.2.1 (genTranscript enc red spec embedIdx o k y.2.1 a).1)) ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  refine prEvent_bind_le' _ _ _ fun ⟨Hout, Hsig⟩ _ => ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  have hswap :
      Pr{let seed ← $ᵗ Seed
         let km ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L))}[
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := km.1, HkdfMask := km.2, Hout, Hsig }
        badSeedHit seed (genTranscript enc red spec embedIdx o k seed a).1] =
      Pr{let x ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (Fin E → S) × (Fin E → L))
         let seed ← $ᵗ Seed}[
        let x' := swapKdf seed embedIdx x
        let o' : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := x'.1, HkdfMask := x'.2.1, Hout, Hsig }
        badSeedHit seed (genTranscript enc red spec embedIdx o' k seed a).1] := by
    rw [pr_swap _ ($ᵗ Seed)]
    refine prEvent_bind_congr' ($ᵗ Seed) _ _ fun seed => ?_
    symm
    have hbij : Function.Bijective (swapKdf (S := S) (L := L) seed embedIdx) :=
      (swapKdf_involutive seed embedIdx).bijective
    rw [SampleableType.prEvent_uniformSample_comp_of_bijective hbij
      (fun x' => badSeedHit seed (genTranscript enc red spec embedIdx
        { H, HkdfSalt := x'.1, HkdfMask := x'.2.1, Hout, Hsig } k seed a).1)]
    let e2 : ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (Fin E → S) × (Fin E → L)) ≃
        ((Seed × KdfIdx → S) × (Seed × KdfIdx → L)) × ((Fin E → S) × (Fin E → L)) :=
      { toFun := fun x => ((x.1, x.2.1), x.2.2)
        invFun := fun y => (y.1.1, y.1.2, y.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    refine (SampleableType.prEvent_uniformSample_equiv e2
      (fun y => badSeedHit seed (genTranscript enc red spec embedIdx
        { H, HkdfSalt := y.1.1, HkdfMask := y.1.2, Hout, Hsig } k seed a).1)).trans ?_
    exact SampleableType.prEvent_uniformSample_fst
      (fun y : (Seed × KdfIdx → S) × (Seed × KdfIdx → L) =>
        badSeedHit seed (genTranscript enc red spec embedIdx
          { H, HkdfSalt := y.1, HkdfMask := y.2, Hout, Hsig } k seed a).1)
  rw [hswap]
  refine prEvent_bind_le' _ _ _ fun ⟨HkdfSalt, HkdfMask, ss, μs⟩ _ => ?_
  let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
    { H, HkdfSalt, HkdfMask, Hout, Hsig }
  let idealKdf : List Seed :=
    let (mv, kdf1, _, _, seen1) := a.trace o []
    match mv with
    | .output _ _ _ => kdf1
    | .request m next =>
      let chal := layer2Chal enc red Hout Hsig
      let rep := spec.sign H chal k m ss μs
      kdf1 ++ ((next rep).trace o seen1).2.1
  have hlen : idealKdf.length ≤ qKdf := by
    obtain ⟨q', hq', hleaf⟩ := kdfWithin_trace_length o Layer2Move.KdfWithin a qKdf hkdf_ok []
    dsimp only [idealKdf]
    rcases htr : a.trace o [] with ⟨mv, kdf1, out1, sig1, seen1⟩
    rw [htr] at hq' hleaf
    dsimp only at hq' hleaf
    cases mv with
    | output _ _ _ =>
      dsimp only
      omega
    | request m next =>
      dsimp only
      obtain ⟨q'', hq'', -⟩ := kdfWithin_trace_length o (fun _ _ => True)
        (next (spec.sign H (layer2Chal enc red Hout Hsig) k m ss μs)) q' (hleaf _) seen1
      rw [List.length_append]
      omega
  have himp : ∀ seed : Seed,
      let x' := swapKdf seed embedIdx (HkdfSalt, HkdfMask, ss, μs)
      let o' : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt := x'.1, HkdfMask := x'.2.1, Hout, Hsig }
      badSeedHit seed (genTranscript enc red spec embedIdx o' k seed a).1 →
      seed ∈ idealKdf := by
    intro seed x' o' hbad
    by_contra hnot
    rcases htr : a.trace o [] with ⟨mv, kdf1, out1, sig1, seen1⟩
    have hnot1 : seed ∉ kdf1 := by
      dsimp only [idealKdf] at hnot
      rw [htr] at hnot
      cases mv with
      | output _ _ _ => exact hnot
      | request _ _ => exact fun h => hnot (List.mem_append_left _ h)
    have hagree (sd : Seed) (hne : sd ≠ seed) :
        (∀ idx, o.HkdfSalt (sd, idx) = o'.HkdfSalt (sd, idx)) ∧
        (∀ idx, o.HkdfMask (sd, idx) = o'.HkdfMask (sd, idx)) := by
      constructor <;> intro idx <;> simp [o, o', x', swapKdf, hne]
    have htr1_eq : a.trace o [] = a.trace o' [] :=
      trace_congr_kdf o o' rfl rfl rfl [] a fun sd hsd =>
        hagree sd (fun h => hnot1 (by rw [htr] at hsd; exact h ▸ hsd))
    have hss_eq : (fun e => o'.HkdfSalt (seed, embedIdx e)) = ss := by
      funext e
      dsimp only [o', x', swapKdf]
      have h : seed = seed ∧ ∃ e' : Fin E, embedIdx e' = embedIdx e := ⟨rfl, e, rfl⟩
      rw [dite_eq_left h]
      exact congrArg ss (embedIdx.injective h.2.choose_spec)
    have hμs_eq : (fun e => o'.HkdfMask (seed, embedIdx e)) = μs := by
      funext e
      dsimp only [o', x', swapKdf]
      have h : seed = seed ∧ ∃ e' : Fin E, embedIdx e' = embedIdx e := ⟨rfl, e, rfl⟩
      rw [dite_eq_left h]
      exact congrArg μs (embedIdx.injective h.2.choose_spec)
    unfold badSeedHit genTranscript at hbad
    rw [← htr1_eq, htr] at hbad
    dsimp only [idealKdf] at hnot
    rw [htr] at hnot
    cases mv with
    | output m ρ g =>
      exact hnot hbad
    | request m next =>
      dsimp only at hbad hnot
      have hnot2 : seed ∉ ((next (spec.sign H (layer2Chal enc red Hout Hsig) k m ss μs)).trace o seen1).2.1 :=
        fun h => hnot (List.mem_append_right _ h)
      have htr2_eq :
          (next (spec.sign H (layer2Chal enc red Hout Hsig) k m ss μs)).trace o seen1 =
          (next (spec.sign H (layer2Chal enc red Hout Hsig) k m ss μs)).trace o' seen1 :=
        trace_congr_kdf o o' rfl rfl rfl seen1 _
          fun sd hsd => hagree sd (fun h => hnot2 (h ▸ hsd))
      rw [hss_eq, hμs_eq] at hbad
      change seed ∈ kdf1 ++ ((next (spec.sign H (layer2Chal enc red Hout Hsig) k m ss μs)).trace o' seen1).2.1 at hbad
      rw [← htr2_eq] at hbad
      exact hnot hbad
  refine (prEvent_mono _ _ (fun seed => seed ∈ idealKdf) himp).trans ?_
  exact (SampleableType.prEvent_uniformSample_mem_le idealKdf).trans (by gcongr)

/-- Generic `prSeedHit` upper bound: `≤ budget.qKdf / |Seed|`. -/
private theorem prSeedHitGen_le {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (budget : Layer2Budget)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (hb : Layer2BudgetOK adv budget) :
    Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
          (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
          (RawDigest := RawDigest) (S := S) (L := L)
       let k ← c.base.keygen o.H
       let a ← adv (c.base.pk k)
       let seed ← $ᵗ Seed}[
      badSeedHit seed (genTranscript enc red spec embedIdx o k seed a).1] ≤
      (budget.qKdf : ℝ≥0∞) / Fintype.card Seed := by
  rw [pr_layer2_base_reorder c adv
    (fun o k a seed => badSeedHit seed (genTranscript enc red spec embedIdx o k seed a).1)]
  refine prEvent_bind_le' _ _ _ fun H _ =>
    prEvent_bind_le' _ _ _ fun k _ =>
    prEvent_bind_le' _ _ _ fun a ha =>
    prSeedHitFixed_le c enc red spec embedIdx H k a budget.qKdf (hb (c.base.pk k) a ha).2.1

/-! ### 6. Generic Layer-2 simulation bridge (fixed-vault `d`-suffix + scalar reduction) -/

/-- Swap scalar `HsigS : SigPreimage → Scalar` and vector `chal : M × (S × L) → (Fin d → Scalar)`
    on all `((m', (s', lt)), i)` with `(m', s') ∈ MS`. Because `encodeSig` takes ONLY `(i, h, lt)`
    (no `m`), injectivity of `f` on `MS × Fin d` relies on `encodeSig` injectivity PLUS
    collision-freeness of `Hout ∘ encodeOut` on `MS`! -/
private noncomputable def swapSigChal {d : Nat}
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (Hout : OutPreimage → HashOut) (MS : Set (M × S))
    (x : (SigPreimage → Scalar) × (M × (S × L) → (Fin d → Scalar))) :
    (SigPreimage → Scalar) × (M × (S × L) → (Fin d → Scalar)) :=
  open Classical in
  let (HsigS, chal) := x
  let f : M × (S × L) → Fin d → SigPreimage :=
    fun l i => enc.encodeSig (i, Hout (enc.encodeOut (l.1, l.2.1)), l.2.2)
  (fun sp =>
     if h : ∃ (l : M × (S × L)) (i : Fin d), (l.1, l.2.1) ∈ MS ∧ f l i = sp then
       chal h.choose h.choose_spec.choose
     else HsigS sp,
   fun l i =>
     if (l.1, l.2.1) ∈ MS then HsigS (f l i) else chal l i)

private theorem swapSigChal_involutive {d : Nat}
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (hencSig : Function.Injective enc.encodeSig)
    (Hout : OutPreimage → HashOut) (MS : Set (M × S))
    (hHoutInj : ∀ a ∈ MS, ∀ b ∈ MS,
      Hout (enc.encodeOut a) = Hout (enc.encodeOut b) → a = b)
    (x : (SigPreimage → Scalar) × (M × (S × L) → (Fin d → Scalar))) :
    swapSigChal enc Hout MS (swapSigChal enc Hout MS x) = x := by
  classical
  rcases x with ⟨HsigS, chal⟩
  let f : M × (S × L) → Fin d → SigPreimage :=
    fun l i => enc.encodeSig (i, Hout (enc.encodeOut (l.1, l.2.1)), l.2.2)
  have hfInj : ∀ l₁ l₂ : M × (S × L), ∀ i₁ i₂ : Fin d,
      (l₁.1, l₁.2.1) ∈ MS → (l₂.1, l₂.2.1) ∈ MS → f l₁ i₁ = f l₂ i₂ → l₁ = l₂ ∧ i₁ = i₂ := by
    rintro ⟨m₁, s₁, lt₁⟩ ⟨m₂, s₂, lt₂⟩ i₁ i₂ h1 h2 heq
    have hs := hencSig heq
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, hh, rfl⟩ := hs
    have hms := hHoutInj (m₁, s₁) h1 (m₂, s₂) h2 hh
    simp only [Prod.mk.injEq] at hms
    obtain ⟨rfl, rfl⟩ := hms
    exact ⟨rfl, rfl⟩
  refine Prod.ext (funext fun sp => ?_) (funext fun l => funext fun i => ?_)
  · dsimp only [swapSigChal]
    split_ifs with h1 h2
    · exact congrArg HsigS h1.choose_spec.choose_spec.2
    · exact absurd h1.choose_spec.choose_spec.1 h2
    · rfl
  · dsimp only [swapSigChal]
    split_ifs with hl hex
    · obtain ⟨hl_eq, hi_eq⟩ := hfInj hex.choose l hex.choose_spec.choose i
        hex.choose_spec.choose_spec.1 hl hex.choose_spec.choose_spec.2
      exact congrArg₂ chal hl_eq hi_eq
    · exact absurd ⟨l, i, hl, rfl⟩ hex
    · rfl

/-- Deterministic Layer-1 out-preimage collector mirroring `translateStrat` when executed
    against `(H, chal)`. Used as the left inverse in the Layer-2 → Layer-1 injection. -/
private noncomputable def collectL1Strat {d : Nat} {α : Type}
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (Hfib : SigPreimage → red.Fiber) (HsigS : SigPreimage → Scalar)
    (chal : M × (S × L) → (Fin d → Scalar)) :
    List (HashOut × M × S) →
    Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α →
    α × List OutPreimage × List (HashOut × M × S)
  | seenOut, .done out => (out, [], seenOut)
  | seenOut, .hash x next =>
      collectL1Strat enc red H HkdfSalt HkdfMask Hout Hfib HsigS chal seenOut (next (H x))
  | seenOut, .kdfSalt sd idx next =>
      collectL1Strat enc red H HkdfSalt HkdfMask Hout Hfib HsigS chal seenOut
        (next (HkdfSalt (sd, idx)))
  | seenOut, .kdfMask sd idx next =>
      collectL1Strat enc red H HkdfSalt HkdfMask Hout Hfib HsigS chal seenOut
        (next (HkdfMask (sd, idx)))
  | seenOut, .hashOut p next =>
      open Classical in
      let h := Hout p
      let seenOut' :=
        if hms : ∃ ms : M × S, enc.encodeOut ms = p then
          (h, hms.choose.1, hms.choose.2) :: seenOut
        else seenOut
      let (res, os, s') :=
        collectL1Strat enc red H HkdfSalt HkdfMask Hout Hfib HsigS chal seenOut' (next h)
      (res, p :: os, s')
  | seenOut, .hashSig sp next =>
      open Classical in
      if hq : ∃ (i : Fin d) (h : HashOut) (lt' : L) (m' : M) (s' : S),
          enc.encodeSig (i, h, lt') = sp ∧ (h, m', s') ∈ seenOut then
        let i := hq.choose
        let lt' := hq.choose_spec.choose_spec.choose
        let m' := hq.choose_spec.choose_spec.choose_spec.choose
        let s' := hq.choose_spec.choose_spec.choose_spec.choose_spec.choose
        collectL1Strat enc red H HkdfSalt HkdfMask Hout Hfib HsigS chal seenOut
          (next (red.lift (Hfib sp) (chal (m', (s', lt')) i)))
      else
        collectL1Strat enc red H HkdfSalt HkdfMask Hout Hfib HsigS chal seenOut
          (next (red.lift (Hfib sp) (HsigS sp)))

private noncomputable def collectL1AllOut {d : Nat}
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (Hfib : SigPreimage → red.Fiber) (HsigS : SigPreimage → Scalar)
    (chal : M × (S × L) → (Fin d → Scalar))
    (k : K) (ss : Fin E → S) (μs : Fin E → L)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    List OutPreimage :=
  let (mv, out1, seenOut1) := collectL1Strat enc red H HkdfSalt HkdfMask Hout Hfib HsigS chal [] a
  match mv with
  | .output m ρ _ => out1 ++ [enc.encodeOut (m, ρ.1)]
  | .request m next =>
    let rep := spec.sign H chal k m ss μs
    let (out, out2, _) :=
      collectL1Strat enc red H HkdfSalt HkdfMask Hout Hfib HsigS chal seenOut1 (next rep)
    let honestOut := List.ofFn (fun e : Fin E => enc.encodeOut (m, spec.saltOf ss e))
    out1 ++ honestOut ++ out2 ++ [enc.encodeOut (out.1, out.2.1.1)]

private theorem translateStrat_run_eq_collectL1 {d : Nat} {α β : Type}
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (Hfib : SigPreimage → red.Fiber) (HsigS : SigPreimage → Scalar)
    (chal : M × (S × L) → (Fin d → Scalar))
    (leaf : α → List (HashOut × M × S) → β)
    (seenOut : List (HashOut × M × S))
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α) :
    (translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leaf seenOut st).run H chal =
      let r := collectL1Strat enc red H HkdfSalt HkdfMask Hout Hfib HsigS chal seenOut st
      leaf r.1 r.2.2 := by
  induction st generalizing seenOut with
  | done out => rfl
  | hash x next ih => exact ih (H x) seenOut
  | kdfSalt sd idx next ih => exact ih (HkdfSalt (sd, idx)) seenOut
  | kdfMask sd idx next ih => exact ih (HkdfMask (sd, idx)) seenOut
  | hashOut p next ih =>
    classical
    dsimp only [translateStrat, collectL1Strat]
    exact ih (Hout p) _
  | hashSig sp next ih =>
    classical
    dsimp only [translateStrat, collectL1Strat]
    split_ifs with hq
    · exact ih _ seenOut
    · exact ih _ seenOut

/-- Step-by-step agreement between `Layer2Strategy.trace` (on lifted `Hsig := lift Hfib HsigS`)
    and `collectL1Strat` under the swapped tables when `¬ badSeedHit` and `¬ badHashTranscript`.
    Notice that `m'` is recovered solely from `seenOut` via collision-freeness of `Hout`! -/
private theorem trace_eq_collectL1 {d : Nat} {α : Type}
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (hencOut : Function.Injective enc.encodeOut)
    (H : X → V) (HkdfSalt HkdfSalt₁ : Seed × KdfIdx → S)
    (HkdfMask HkdfMask₁ : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut)
    (Hfib : SigPreimage → red.Fiber)
    (HsigS HsigS₁ : SigPreimage → Scalar)
    (chal₁ : M × (S × L) → (Fin d → Scalar))
    (allOut : List OutPreimage)
    (hNoCol : ∀ p₁ ∈ allOut, ∀ p₂ ∈ allOut, p₁ ≠ p₂ → Hout p₁ ≠ Hout p₂)
    (hChal : ∀ m' s' lt' i, enc.encodeOut (m', s') ∈ allOut →
      chal₁ (m', (s', lt')) i = HsigS (enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt')))
    (hSigOut : ∀ sp,
      (∀ m' s' lt' i, enc.encodeOut (m', s') ∈ allOut →
        enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt') ≠ sp) →
      HsigS₁ sp = HsigS sp)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
    (seen : List HashOut) (seenOut : List (HashOut × M × S))
    (hSeenInv : ∀ h, h ∈ seen → ∃ p ∈ allOut, Hout p = h ∧
      (∀ m' s', enc.encodeOut (m', s') = p → (h, m', s') ∈ seenOut))
    (hSeenOutInv : ∀ h m' s', (h, m', s') ∈ seenOut →
      enc.encodeOut (m', s') ∈ allOut ∧ Hout (enc.encodeOut (m', s')) = h)
    (hkdf : ∀ sd ∈ (st.trace
        { H, HkdfSalt, HkdfMask, Hout, Hsig := fun sp => red.lift (Hfib sp) (HsigS sp) } seen).2.1,
      (∀ idx, HkdfSalt₁ (sd, idx) = HkdfSalt (sd, idx)) ∧
      (∀ idx, HkdfMask₁ (sd, idx) = HkdfMask (sd, idx)))
    (hOutSub : ∀ p ∈ (st.trace
        { H, HkdfSalt, HkdfMask, Hout, Hsig := fun sp => red.lift (Hfib sp) (HsigS sp) } seen).2.2.1,
      p ∈ allOut)
    (hNoPre : ∀ x ∈ (st.trace
        { H, HkdfSalt, HkdfMask, Hout, Hsig := fun sp => red.lift (Hfib sp) (HsigS sp) } seen).2.2.2.1,
      ∀ (i : Fin d) h lt',
        enc.encodeSig (i, h, lt') = x.1 → h ∉ x.2 → ∀ p' ∈ allOut, Hout p' ≠ h) :
    let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
      { H, HkdfSalt, HkdfMask, Hout, Hsig := fun sp => red.lift (Hfib sp) (HsigS sp) }
    let rL2 := st.trace o seen
    let rL1 := collectL1Strat enc red H HkdfSalt₁ HkdfMask₁ Hout Hfib HsigS₁ chal₁ seenOut st
    rL1.1 = rL2.1 ∧ rL1.2.1 = rL2.2.2.1 ∧
    (∀ h, h ∈ rL2.2.2.2.2 → ∃ p ∈ allOut, Hout p = h ∧
      (∀ m' s', enc.encodeOut (m', s') = p → (h, m', s') ∈ rL1.2.2)) ∧
    (∀ h m' s', (h, m', s') ∈ rL1.2.2 →
      enc.encodeOut (m', s') ∈ allOut ∧ Hout (enc.encodeOut (m', s')) = h) := by
  induction st generalizing seen seenOut with
  | done out =>
    exact ⟨rfl, rfl, hSeenInv, hSeenOutInv⟩
  | hash x next ih =>
    exact ih (H x) seen seenOut hSeenInv hSeenOutInv hkdf hOutSub hNoPre
  | kdfSalt sd idx next ih =>
    have hsd := (hkdf sd List.mem_cons_self).1 idx
    dsimp only [Layer2Strategy.trace, collectL1Strat]
    rw [hsd]
    exact ih (HkdfSalt (sd, idx)) seen seenOut hSeenInv hSeenOutInv
      (fun sd' h' => hkdf sd' (List.mem_cons_of_mem sd h')) hOutSub hNoPre
  | kdfMask sd idx next ih =>
    have hsd := (hkdf sd List.mem_cons_self).2 idx
    dsimp only [Layer2Strategy.trace, collectL1Strat]
    rw [hsd]
    exact ih (HkdfMask (sd, idx)) seen seenOut hSeenInv hSeenOutInv
      (fun sd' h' => hkdf sd' (List.mem_cons_of_mem sd h')) hOutSub hNoPre
  | hashOut p next ih =>
    classical
    have hp_mem : p ∈ allOut := hOutSub p List.mem_cons_self
    dsimp only [Layer2Strategy.trace, collectL1Strat]
    let seenOut' :=
      if hms : ∃ ms : M × S, enc.encodeOut ms = p then
        (Hout p, hms.choose.1, hms.choose.2) :: seenOut
      else seenOut
    have hSeenInv' : ∀ h, h ∈ Hout p :: seen → ∃ q ∈ allOut, Hout q = h ∧
        (∀ m' s', enc.encodeOut (m', s') = q → (h, m', s') ∈ seenOut') := by
      intro h hh
      rcases List.mem_cons.mp hh with rfl | hseen
      · refine ⟨p, hp_mem, rfl, fun m' s' hms => ?_⟩
        have hex : ∃ ms : M × S, enc.encodeOut ms = p := ⟨(m', s'), hms⟩
        have heq : hex.choose = (m', s') := hencOut (hex.choose_spec.trans hms.symm)
        simp only [seenOut', hex, ↓reduceDIte, heq, List.mem_cons_self]
      · obtain ⟨q, hq, hhq, hso⟩ := hSeenInv h hseen
        refine ⟨q, hq, hhq, fun m' s' hms => ?_⟩
        have hmem := hso m' s' hms
        dsimp only [seenOut']
        split_ifs
        · exact List.mem_cons_of_mem _ hmem
        · exact hmem
    have hSeenOutInv' : ∀ h m' s', (h, m', s') ∈ seenOut' →
        enc.encodeOut (m', s') ∈ allOut ∧ Hout (enc.encodeOut (m', s')) = h := by
      intro h m' s' hmem
      dsimp only [seenOut'] at hmem
      split_ifs at hmem with hex
      · rcases List.mem_cons.mp hmem with heq | hmem'
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, hm', hs'⟩ := heq
          have hms_eq : (m', s') = hex.choose := Prod.ext hm' hs'
          have hp_eq : enc.encodeOut (m', s') = p := by
            rw [hms_eq]
            exact hex.choose_spec
          rw [hp_eq]
          exact ⟨hp_mem, rfl⟩
        · exact hSeenOutInv h m' s' hmem'
      · exact hSeenOutInv h m' s' hmem
    obtain ⟨h1, h2, h3, h4⟩ := ih (Hout p) (Hout p :: seen) seenOut'
      hSeenInv' hSeenOutInv' hkdf
      (fun q hq => hOutSub q (List.mem_cons_of_mem p hq)) hNoPre
    exact ⟨h1, by rw [h2], h3, h4⟩
  | hashSig sp next ih =>
    classical
    dsimp only [Layer2Strategy.trace, collectL1Strat]
    have hNoPreHead := hNoPre (sp, seen) List.mem_cons_self
    have hNoPreTail : ∀ x ∈ ((next (red.lift (Hfib sp) (HsigS sp))).trace
          { H, HkdfSalt, HkdfMask, Hout, Hsig := fun sp => red.lift (Hfib sp) (HsigS sp) } seen).2.2.2.1,
        ∀ (i : Fin d) h lt', enc.encodeSig (i, h, lt') = x.1 → h ∉ x.2 →
          ∀ p' ∈ allOut, Hout p' ≠ h :=
      fun x hx => hNoPre x (List.mem_cons_of_mem _ hx)
    split_ifs with hq
    · let i := hq.choose
      let h := hq.choose_spec.choose
      let lt' := hq.choose_spec.choose_spec.choose
      let m' := hq.choose_spec.choose_spec.choose_spec.choose
      let s' := hq.choose_spec.choose_spec.choose_spec.choose_spec.choose
      have hspec : enc.encodeSig (i, h, lt') = sp ∧ (h, m', s') ∈ seenOut :=
        hq.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      obtain ⟨hmem_all, hh_eq⟩ := hSeenOutInv h m' s' hspec.2
      have hchal_eq : chal₁ (m', (s', lt')) i = HsigS sp := by
        rw [hChal m' s' lt' i hmem_all, hh_eq, hspec.1]
      rw [hchal_eq]
      exact ih (red.lift (Hfib sp) (HsigS sp)) seen seenOut hSeenInv hSeenOutInv
        hkdf hOutSub hNoPreTail
    · have hsig_eq : HsigS₁ sp = HsigS sp := by
        refine hSigOut sp fun m' s' lt' i hmem heq => ?_
        set h := Hout (enc.encodeOut (m', s'))
        by_cases hseen : h ∈ seen
        · obtain ⟨q, hq_all, hhq, hso⟩ := hSeenInv h hseen
          have hq_eq : q = enc.encodeOut (m', s') := by
            by_contra hne
            exact hNoCol q hq_all (enc.encodeOut (m', s')) hmem hne hhq
          subst hq_eq
          exact hq ⟨i, h, lt', m', s', heq, hso m' s' rfl⟩
        · exact hNoPreHead i h lt' heq hseen (enc.encodeOut (m', s')) hmem rfl
      rw [hsig_eq]
      exact ih (red.lift (Hfib sp) (HsigS sp)) seen seenOut hSeenInv hSeenOutInv
        hkdf hOutSub hNoPreTail

/-- Pointwise fixed-`(H, k, a)` lifted injection step supporting oracle-dependent label checks
    `checkSig` (in the Layer-2 world) matched by `checkL1` (in the translated Layer-1 world). -/
private theorem layer2_sim_lifted_fixed {d : Nat}
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (hencOut : Function.Injective enc.encodeOut)
    (hencSig : Function.Injective enc.encodeSig)
    (checkSig : (Seed × KdfIdx → S) → (Seed × KdfIdx → L) →
      (OutPreimage → HashOut) → (SigPreimage → RawDigest) →
      Option ((S × L) × G) → P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (checkL1 : (Seed × KdfIdx → S) → (Seed × KdfIdx → L) →
      (OutPreimage → HashOut) → (SigPreimage → red.Fiber) → (SigPreimage → Scalar) →
      (M × (S × L) → (Fin d → Scalar)) → Option ((S × L) × G) →
      P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (rule : WinRule M (S × L) G)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (H : X → V) (k : K)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (hcheckMatch : ∀ (HkdfSalt HkdfSalt₁ : Seed × KdfIdx → S)
      (HkdfMask HkdfMask₁ : Seed × KdfIdx → L)
      (Hout : OutPreimage → HashOut) (Hfib : SigPreimage → red.Fiber)
      (HsigS HsigS₁ : SigPreimage → Scalar)
      (chal : M × (S × L) → (Fin d → Scalar)) (seed : Seed),
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt, HkdfMask, Hout, Hsig := fun sp => red.lift (Hfib sp) (HsigS sp) }
      let tr := genTranscript enc red spec embedIdx o k seed a
      ¬ badHashTranscript enc Hout tr.2.1 tr.2.2 →
      ¬ badSeedHit seed tr.1 →
      (∀ sd ≠ seed, (∀ idx, HkdfSalt₁ (sd, idx) = HkdfSalt (sd, idx)) ∧
        (∀ idx, HkdfMask₁ (sd, idx) = HkdfMask (sd, idx))) →
      (∀ m' s' lt' (i : Fin d), enc.encodeOut (m', s') ∈ tr.2.1 →
        chal (m', (s', lt')) i = HsigS (enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt'))) →
      (∀ sp, (∀ m' s' lt' (i : Fin d), enc.encodeOut (m', s') ∈ tr.2.1 →
          enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt') ≠ sp) →
        HsigS₁ sp = HsigS sp) →
      match a.run o with
      | .output m ρ g =>
        checkSig HkdfSalt HkdfMask Hout o.Hsig none (c.base.pk k) (m, ρ) (chal (m, ρ)) g =
        checkL1 HkdfSalt₁ HkdfMask₁ Hout Hfib HsigS₁ chal none (c.base.pk k) (m, ρ) (chal (m, ρ)) g
      | .request m next =>
        let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
        let μs : Fin E → L := fun e => HkdfMask (seed, embedIdx e)
        let rep := spec.sign H (layer2Chal enc red Hout o.Hsig) k m ss μs
        let out := (next rep).run o
        checkSig HkdfSalt HkdfMask Hout o.Hsig rep (c.base.pk k) (out.1, out.2.1)
          (chal (out.1, out.2.1)) out.2.2 =
        checkL1 HkdfSalt₁ HkdfMask₁ Hout Hfib HsigS₁ chal rep (c.base.pk k) (out.1, out.2.1)
          (chal (out.1, out.2.1)) out.2.2) :
    let l2Win (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
        (seed : Seed) : Prop :=
      let chal := layer2Chal enc red o.Hout o.Hsig
      match a.run o with
      | .output m ρ g => verifyWith c (checkSig o.HkdfSalt o.HkdfMask o.Hout o.Hsig none) o.H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let ss : Fin E → S := fun e => o.HkdfSalt (seed, embedIdx e)
        let μs : Fin E → L := fun e => o.HkdfMask (seed, embedIdx e)
        let rep := spec.sign o.H chal k m ss μs
        let out := (next rep).run o
        rule m rep out ∧ verifyWith c (checkSig o.HkdfSalt o.HkdfMask o.Hout o.Hsig rep) o.H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true
    let l2Bad (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
        (seed : Seed) : Prop :=
      let tr := genTranscript enc red spec embedIdx o k seed a
      badHashTranscript enc o.Hout tr.2.1 tr.2.2 ∨ badSeedHit seed tr.1
    Pr{let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                      (OutPreimage → HashOut) × Seed ×
                      (SigPreimage → red.Fiber) × (SigPreimage → Scalar))}[
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1,
          Hsig := fun sp => red.lift (rest.2.2.2.2.1 sp) (rest.2.2.2.2.2 sp) }
      l2Win o rest.2.2.2.1 ∧ ¬ l2Bad o rest.2.2.2.1] ≤
    Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
       let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
       let Hout ← $ᵗ (OutPreimage → HashOut)
       let Hfib ← $ᵗ (SigPreimage → red.Fiber)
       let HsigS ← $ᵗ (SigPreimage → Scalar)
       let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
       let ss ← $ᵗ (Fin E → S)
       let μs ← $ᵗ (Fin E → L)}[
      let t := translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS a
      match t.run H chal with
      | .output m ρ g => verifyWith c (checkL1 HkdfSalt HkdfMask Hout Hfib HsigS chal none) H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let rep := spec.sign H chal k m ss μs
        let out := (next rep).run H chal
        rule m rep out ∧ verifyWith c (checkL1 HkdfSalt HkdfMask Hout Hfib HsigS chal rep) H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] := by
  classical
  dsimp only
  let l2Win (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
      (seed : Seed) : Prop :=
    let chal := layer2Chal enc red o.Hout o.Hsig
    match a.run o with
    | .output m ρ g => verifyWith c (checkSig o.HkdfSalt o.HkdfMask o.Hout o.Hsig none) o.H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let ss : Fin E → S := fun e => o.HkdfSalt (seed, embedIdx e)
      let μs : Fin E → L := fun e => o.HkdfMask (seed, embedIdx e)
      let rep := spec.sign o.H chal k m ss μs
      let out := (next rep).run o
      rule m rep out ∧ verifyWith c (checkSig o.HkdfSalt o.HkdfMask o.Hout o.Hsig rep) o.H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true
  let l2Bad (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
      (seed : Seed) : Prop :=
    let tr := genTranscript enc red spec embedIdx o k seed a
    badHashTranscript enc o.Hout tr.2.1 tr.2.2 ∨ badSeedHit seed tr.1
  let Ω := ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (Fin E → S) × (Fin E → L)) ×
    ((SigPreimage → Scalar) × (M × (S × L) → (Fin d → Scalar)))
  have hL2_eq :
      Pr{let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                        (OutPreimage → HashOut) × Seed ×
                        (SigPreimage → red.Fiber) × (SigPreimage → Scalar))}[
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1,
            Hsig := fun sp => red.lift (rest.2.2.2.2.1 sp) (rest.2.2.2.2.2 sp) }
        l2Win o rest.2.2.2.1 ∧ ¬ l2Bad o rest.2.2.2.1] =
      Pr{let Hout ← $ᵗ (OutPreimage → HashOut)
         let Hfib ← $ᵗ (SigPreimage → red.Fiber)
         let seed ← $ᵗ Seed
         let ω ← $ᵗ Ω}[
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := ω.1.1, HkdfMask := ω.1.2.1, Hout,
            Hsig := fun sp => red.lift (Hfib sp) (ω.2.1 sp) }
        l2Win o seed ∧ ¬ l2Bad o seed] := by
    let eL : ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
              (OutPreimage → HashOut) × Seed ×
              (SigPreimage → red.Fiber) × (SigPreimage → Scalar)) ≃
             (OutPreimage → HashOut) × (SigPreimage → red.Fiber) × Seed ×
             ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (SigPreimage → Scalar)) :=
      { toFun := fun x => (x.2.2.1, x.2.2.2.2.1, x.2.2.2.1, (x.1, x.2.1, x.2.2.2.2.2))
        invFun := fun y => (y.2.2.2.1, y.2.2.2.2.1, y.1, y.2.2.1, y.2.1, y.2.2.2.2.2)
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, ⟨_, _, _⟩⟩ => rfl }
    refine (SampleableType.prEvent_uniformSample_equiv eL
      (fun y =>
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := y.2.2.2.1, HkdfMask := y.2.2.2.2.1, Hout := y.1,
            Hsig := fun sp => red.lift (y.2.1 sp) (y.2.2.2.2.2 sp) }
        l2Win o y.2.2.1 ∧ ¬ l2Bad o y.2.2.1)).trans ?_
    rw [SampleableType.prEvent_uniformSample_prod]
    refine prEvent_bind_congr' ($ᵗ (OutPreimage → HashOut)) _ _ fun Hout => ?_
    rw [SampleableType.prEvent_uniformSample_prod]
    refine prEvent_bind_congr' ($ᵗ (SigPreimage → red.Fiber)) _ _ fun Hfib => ?_
    rw [SampleableType.prEvent_uniformSample_prod]
    refine prEvent_bind_congr' ($ᵗ Seed) _ _ fun seed => ?_
    let eR : Ω ≃ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (SigPreimage → Scalar)) ×
                 (((Fin E → S) × (Fin E → L)) × (M × (S × L) → (Fin d → Scalar))) :=
      { toFun := fun ω => ((ω.1.1, ω.1.2.1, ω.2.1), (ω.1.2.2, ω.2.2))
        invFun := fun y => ((y.1.1, y.1.2.1, y.2.1), (y.1.2.2, y.2.2))
        left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
    symm
    refine (SampleableType.prEvent_uniformSample_equiv eR
      (fun y =>
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := y.1.1, HkdfMask := y.1.2.1, Hout,
            Hsig := fun sp => red.lift (Hfib sp) (y.1.2.2 sp) }
        l2Win o seed ∧ ¬ l2Bad o seed)).trans ?_
    exact SampleableType.prEvent_uniformSample_fst
      (fun y : (Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (SigPreimage → Scalar) =>
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := y.1, HkdfMask := y.2.1, Hout,
            Hsig := fun sp => red.lift (Hfib sp) (y.2.2 sp) }
        l2Win o seed ∧ ¬ l2Bad o seed)
  let l1Win (Hout : OutPreimage → HashOut) (Hfib : SigPreimage → red.Fiber) (ω : Ω) : Prop :=
    let t := translateTree enc red ω.1.1 ω.1.2.1 Hout Hfib ω.2.1 a
    match t.run H ω.2.2 with
    | .output m ρ g => verifyWith c (checkL1 ω.1.1 ω.1.2.1 Hout Hfib ω.2.1 ω.2.2 none) H ω.2.2 (c.base.pk k) m ρ g = true
    | .request m next =>
      let rep := spec.sign H ω.2.2 k m ω.1.2.2.1 ω.1.2.2.2
      let out := (next rep).run H ω.2.2
      rule m rep out ∧ verifyWith c (checkL1 ω.1.1 ω.1.2.1 Hout Hfib ω.2.1 ω.2.2 rep) H ω.2.2 (c.base.pk k) out.1 out.2.1 out.2.2 = true
  have hL1_eq :
      Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
         let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
         let Hout ← $ᵗ (OutPreimage → HashOut)
         let Hfib ← $ᵗ (SigPreimage → red.Fiber)
         let HsigS ← $ᵗ (SigPreimage → Scalar)
         let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
         let ss ← $ᵗ (Fin E → S)
         let μs ← $ᵗ (Fin E → L)}[
        let t := translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS a
        match t.run H chal with
        | .output m ρ g => verifyWith c (checkL1 HkdfSalt HkdfMask Hout Hfib HsigS chal none) H chal (c.base.pk k) m ρ g = true
        | .request m next =>
          let rep := spec.sign H chal k m ss μs
          let out := (next rep).run H chal
          rule m rep out ∧ verifyWith c (checkL1 HkdfSalt HkdfMask Hout Hfib HsigS chal rep) H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] =
      Pr{let Hout ← $ᵗ (OutPreimage → HashOut)
         let Hfib ← $ᵗ (SigPreimage → red.Fiber)
         let seed ← $ᵗ Seed
         let ω ← $ᵗ Ω}[l1Win Hout Hfib ω] := by
    trans Pr{let z ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                         (OutPreimage → HashOut) × (SigPreimage → red.Fiber) ×
                         (SigPreimage → Scalar) × (M × (S × L) → (Fin d → Scalar)) ×
                         (Fin E → S) × (Fin E → L))}[
      l1Win z.2.2.1 z.2.2.2.1
        ((z.1, z.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2), (z.2.2.2.2.1, z.2.2.2.2.2.1))]
    · symm
      rw [SampleableType.prEvent_uniformSample_prod]
      refine prEvent_bind_congr' ($ᵗ (Seed × KdfIdx → S)) _ _ fun HkdfSalt => ?_
      rw [SampleableType.prEvent_uniformSample_prod]
      refine prEvent_bind_congr' ($ᵗ (Seed × KdfIdx → L)) _ _ fun HkdfMask => ?_
      rw [SampleableType.prEvent_uniformSample_prod]
      refine prEvent_bind_congr' ($ᵗ (OutPreimage → HashOut)) _ _ fun Hout => ?_
      rw [SampleableType.prEvent_uniformSample_prod]
      refine prEvent_bind_congr' ($ᵗ (SigPreimage → red.Fiber)) _ _ fun Hfib => ?_
      rw [SampleableType.prEvent_uniformSample_prod]
      refine prEvent_bind_congr' ($ᵗ (SigPreimage → Scalar)) _ _ fun HsigS => ?_
      rw [SampleableType.prEvent_uniformSample_prod]
      refine prEvent_bind_congr' ($ᵗ (M × (S × L) → (Fin d → Scalar))) _ _ fun chal => ?_
      rw [SampleableType.prEvent_uniformSample_prod]
    · let e8 : ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                (OutPreimage → HashOut) × (SigPreimage → red.Fiber) ×
                (SigPreimage → Scalar) × (M × (S × L) → (Fin d → Scalar)) ×
                (Fin E → S) × (Fin E → L)) ≃
               (OutPreimage → HashOut) × (SigPreimage → red.Fiber) × Ω :=
        { toFun := fun z =>
            (z.2.2.1, z.2.2.2.1,
              ((z.1, z.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2), (z.2.2.2.2.1, z.2.2.2.2.2.1)))
          invFun := fun y =>
            (y.2.2.1.1, y.2.2.1.2.1, y.1, y.2.1,
              y.2.2.2.1, y.2.2.2.2, y.2.2.1.2.2.1, y.2.2.1.2.2.2)
          left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩⟩ => rfl }
      refine (SampleableType.prEvent_uniformSample_equiv e8
        (fun y => l1Win y.1 y.2.1 y.2.2)).trans ?_
      rw [SampleableType.prEvent_uniformSample_prod]
      refine prEvent_bind_congr' ($ᵗ (OutPreimage → HashOut)) _ _ fun Hout => ?_
      rw [SampleableType.prEvent_uniformSample_prod]
      refine prEvent_bind_congr' ($ᵗ (SigPreimage → red.Fiber)) _ _ fun Hfib => ?_
      rw [pr_swap ($ᵗ Seed) ($ᵗ Ω)]
      exact (pr_add_unused ($ᵗ Ω) (fun ω => l1Win Hout Hfib ω)).symm
  rw [hL2_eq, hL1_eq]
  refine prEvent_bind_mono' _ _ _ fun Hout _ =>
    prEvent_bind_mono' _ _ _ fun Hfib _ =>
    prEvent_bind_mono' _ _ _ fun seed _ => ?_
  let P (ω : Ω) : Prop :=
    let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
      { H, HkdfSalt := ω.1.1, HkdfMask := ω.1.2.1, Hout,
        Hsig := fun sp => red.lift (Hfib sp) (ω.2.1 sp) }
    l2Win o seed ∧ ¬ l2Bad o seed
  let Q (ω : Ω) : Prop := l1Win Hout Hfib ω
  let fwd (ω : Ω) : Ω :=
    let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
      { H, HkdfSalt := ω.1.1, HkdfMask := ω.1.2.1, Hout,
        Hsig := fun sp => red.lift (Hfib sp) (ω.2.1 sp) }
    let tr := genTranscript enc red spec embedIdx o k seed a
    let MS : Set (M × S) := {ms | enc.encodeOut ms ∈ tr.2.1}
    (swapKdf seed embedIdx ω.1, swapSigChal enc Hout MS ω.2)
  let bwd (ω₁ : Ω) : Ω :=
    let allOut₁ := collectL1AllOut enc red spec H ω₁.1.1 ω₁.1.2.1 Hout Hfib ω₁.2.1 ω₁.2.2
      k ω₁.1.2.2.1 ω₁.1.2.2.2 a
    let MS₁ : Set (M × S) := {ms | enc.encodeOut ms ∈ allOut₁}
    (swapKdf seed embedIdx ω₁.1, swapSigChal enc Hout MS₁ ω₁.2)
  have hmain : ∀ ω : Ω, P ω → Q (fwd ω) ∧ bwd (fwd ω) = ω := by
    intro ω hP
    obtain ⟨hwin, hnotbad⟩ := hP
    let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
      { H, HkdfSalt := ω.1.1, HkdfMask := ω.1.2.1, Hout,
        Hsig := fun sp => red.lift (Hfib sp) (ω.2.1 sp) }
    let tr := genTranscript enc red spec embedIdx o k seed a
    let allOut := tr.2.1
    let MS : Set (M × S) := {ms | enc.encodeOut ms ∈ allOut}
    have hnotHash : ¬ badHashTranscript enc Hout tr.2.1 tr.2.2 := fun h => hnotbad (Or.inl h)
    have hnotSeed : ¬ badSeedHit seed tr.1 := fun h => hnotbad (Or.inr h)
    have hNoCol : ∀ p₁ ∈ allOut, ∀ p₂ ∈ allOut, p₁ ≠ p₂ → Hout p₁ ≠ Hout p₂ := by
      intro p₁ h1 p₂ h2 hne heq
      exact hnotHash (Or.inl ⟨p₁, h1, p₂, h2, hne, heq⟩)
    have hNoPreAll : ∀ x ∈ tr.2.2, ∀ (i : Fin d) h lt',
        enc.encodeSig (i, h, lt') = x.1 → h ∉ x.2 → ∀ p' ∈ allOut, Hout p' ≠ h := by
      intro x hx i h lt' heq hnotseen p' hp' hpeq
      exact hnotHash (Or.inr ⟨x, hx, i, h, lt', heq, hnotseen, p', hp', hpeq⟩)
    let ω₁ := fwd ω
    have hKdfAgree (sd : Seed) (hne : sd ≠ seed) :
        (∀ idx, ω₁.1.1 (sd, idx) = o.HkdfSalt (sd, idx)) ∧
        (∀ idx, ω₁.1.2.1 (sd, idx) = o.HkdfMask (sd, idx)) := by
      constructor <;> intro idx <;> simp [ω₁, fwd, swapKdf, o, hne]
    have hss₁ : ω₁.1.2.2.1 = fun e => o.HkdfSalt (seed, embedIdx e) := rfl
    have hμs₁ : ω₁.1.2.2.2 = fun e => o.HkdfMask (seed, embedIdx e) := rfl
    have hChal₁ : ∀ m' s' lt' (i : Fin d), enc.encodeOut (m', s') ∈ allOut →
        ω₁.2.2 (m', (s', lt')) i = ω.2.1 (enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt')) := by
      intro m' s' lt' i hmem
      dsimp only [ω₁, fwd, swapSigChal]
      have hms : (m', s') ∈ {ms | enc.encodeOut ms ∈ (genTranscript enc red spec embedIdx o k seed a).2.1} := hmem
      exact ite_eq_left hms
    have hChal₁_vec : ∀ m' s' lt', enc.encodeOut (m', s') ∈ allOut →
        ω₁.2.2 (m', (s', lt')) = layer2Chal enc red Hout o.Hsig (m', (s', lt')) := by
      intro m' s' lt' hmem
      funext i
      rw [hChal₁ m' s' lt' i hmem]
      simp only [layer2Chal, o, red.reduce_lift]
    have hSigOut₁ : ∀ sp,
        (∀ m' s' lt' (i : Fin d), enc.encodeOut (m', s') ∈ allOut →
          enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt') ≠ sp) →
        ω₁.2.1 sp = ω.2.1 sp := by
      intro sp hne
      dsimp only [ω₁, fwd, swapSigChal]
      have hnot : ¬ ∃ (l : M × (S × L)) (i : Fin d),
          (l.1, l.2.1) ∈ {ms | enc.encodeOut ms ∈ (genTranscript enc red spec embedIdx o k seed a).2.1} ∧
          enc.encodeSig (i, Hout (enc.encodeOut (l.1, l.2.1)), l.2.2) = sp := by
        rintro ⟨⟨m', s', lt'⟩, i, hmem, heq⟩
        exact hne m' s' lt' i hmem heq
      exact dite_eq_right hnot
    let tr1 := a.trace o []
    have hnotSeed1 : seed ∉ tr1.2.1 := by
      unfold badSeedHit at hnotSeed
      dsimp only [tr, genTranscript] at hnotSeed
      cases hmv : tr1.1 with
      | output _ _ _ => rw [hmv] at hnotSeed; exact hnotSeed
      | request _ _ => rw [hmv] at hnotSeed; exact fun h => hnotSeed (List.mem_append_left _ h)
    have hOutSub1 : ∀ p ∈ tr1.2.2.1, p ∈ allOut := by
      intro p hp
      dsimp only [allOut, tr, genTranscript]
      cases hmv : tr1.1 with
      | output _ _ _ => exact List.mem_append_left _ hp
      | request _ _ => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))
    have hNoPre1 : ∀ x ∈ tr1.2.2.2.1, ∀ (i : Fin d) h lt',
        enc.encodeSig (i, h, lt') = x.1 → h ∉ x.2 → ∀ p' ∈ allOut, Hout p' ≠ h := by
      intro x hx
      refine hNoPreAll x ?_
      dsimp only [tr, genTranscript]
      cases hmv : tr1.1 with
      | output _ _ _ => exact hx
      | request _ _ => exact List.mem_append_left _ hx
    obtain ⟨hmv_eq, hout1_eq, hseen1_inv, hseenOut1_inv⟩ :=
      trace_eq_collectL1 enc red hencOut H ω.1.1 ω₁.1.1 ω.1.2.1 ω₁.1.2.1 Hout Hfib ω.2.1
        ω₁.2.1 ω₁.2.2 allOut hNoCol hChal₁ hSigOut₁ a [] []
        (fun h hh => by simp at hh) (fun h m' s' => by simp)
        (fun sd hsd => hKdfAgree sd (fun heq => hnotSeed1 (heq ▸ hsd)))
        hOutSub1 hNoPre1
    have hrun_t := translateStrat_run_eq_collectL1 enc red H ω₁.1.1 ω₁.1.2.1 Hout Hfib
      ω₁.2.1 ω₁.2.2
      (fun mv seenOut =>
        match mv with
        | .output m ρ g => Move.output m ρ g
        | .request m next =>
          Move.request m fun rep =>
            translateStrat enc red ω₁.1.1 ω₁.1.2.1 Hout Hfib ω₁.2.1 (fun out _ => out)
              seenOut (next rep))
      [] a
    have hL1Out_and_Q : Q ω₁ ∧
        collectL1AllOut enc red spec H ω₁.1.1 ω₁.1.2.1 Hout Hfib ω₁.2.1 ω₁.2.2
          k ω₁.1.2.2.1 ω₁.1.2.2.2 a = allOut := by
      rcases hcol1 : collectL1Strat enc red H ω₁.1.1 ω₁.1.2.1 Hout Hfib ω₁.2.1 ω₁.2.2 [] a with
        ⟨mv₁, out1₁, seenOut1₁⟩
      rw [hcol1] at hmv_eq hout1_eq hrun_t
      dsimp only at hmv_eq hout1_eq hrun_t
      cases hmv : tr1.1 with
      | output m ρ g =>
        have hmv1 : mv₁ = .output m ρ g := hmv_eq.trans hmv
        have hallOut_eq : allOut = tr1.2.2.1 ++ [enc.encodeOut (m, ρ.1)] := by
          simp only [allOut, tr, genTranscript, tr1, hmv]
        have hfin_mem : enc.encodeOut (m, ρ.1) ∈ allOut := by
          rw [hallOut_eq]; simp
        have hQ : Q ω₁ := by
          dsimp only [Q, l1Win, translateTree]
          rw [hrun_t, hmv1]
          dsimp only
          dsimp only [l2Win, Layer2Strategy.run] at hwin
          rw [hmv] at hwin
          dsimp only at hwin
          have hch := hChal₁_vec m ρ.1 ρ.2 hfin_mem
          have hcm := hcheckMatch ω.1.1 ω₁.1.1 ω.1.2.1 ω₁.1.2.1 Hout Hfib ω.2.1 ω₁.2.1 ω₁.2.2 seed
            hnotHash hnotSeed hKdfAgree hChal₁ hSigOut₁
          dsimp only [Layer2Strategy.run] at hcm
          rw [hmv] at hcm
          dsimp only at hcm
          unfold verifyWith at hwin ⊢
          rw [← hcm]
          simpa only [hch] using hwin
        have hcol : collectL1AllOut enc red spec H ω₁.1.1 ω₁.1.2.1 Hout Hfib ω₁.2.1 ω₁.2.2
            k ω₁.1.2.2.1 ω₁.1.2.2.2 a = allOut := by
          unfold collectL1AllOut
          rw [hcol1, hmv1]
          dsimp only
          rw [hout1_eq, hallOut_eq]
        exact ⟨hQ, hcol⟩
      | request m next =>
        have hmv1 : mv₁ = .request m next := hmv_eq.trans hmv
        let ss := fun e => o.HkdfSalt (seed, embedIdx e)
        let μs := fun e => o.HkdfMask (seed, embedIdx e)
        let rep := spec.sign H (layer2Chal enc red Hout o.Hsig) k m ss μs
        let tr2 := (next rep).trace o tr1.2.2.2.2
        have hallOut_eq : allOut =
            tr1.2.2.1 ++ List.ofFn (fun e : Fin E => enc.encodeOut (m, spec.saltOf ss e)) ++
              tr2.2.2.1 ++ [enc.encodeOut (tr2.1.1, tr2.1.2.1.1)] := by
          simp only [allOut, tr, genTranscript, tr1, tr2, hmv, ss, μs, rep, o]
        have hrep_eq : spec.sign H ω₁.2.2 k m ω₁.1.2.2.1 ω₁.1.2.2.2 = rep := by
          rw [hss₁, hμs₁]
          refine spec.congr H ω₁.2.2 (layer2Chal enc red Hout o.Hsig) k m ss μs fun e lt => ?_
          refine hChal₁_vec m (spec.saltOf ss e) lt ?_
          rw [hallOut_eq]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_ofFn.mpr ⟨e, rfl⟩)))
        have hnotSeed2 : seed ∉ tr2.2.1 := by
          unfold badSeedHit at hnotSeed
          simp only [tr, genTranscript, tr1, hmv, o] at hnotSeed
          exact fun h => hnotSeed (List.mem_append_right _ h)
        have hOutSub2 : ∀ p ∈ tr2.2.2.1, p ∈ allOut := by
          intro p hp
          rw [hallOut_eq]
          exact List.mem_append_left _ (List.mem_append_right _ hp)
        have hNoPre2 : ∀ x ∈ tr2.2.2.2.1, ∀ (i : Fin d) h lt',
            enc.encodeSig (i, h, lt') = x.1 → h ∉ x.2 → ∀ p' ∈ allOut, Hout p' ≠ h := by
          intro x hx
          refine hNoPreAll x ?_
          simp only [tr, genTranscript, tr1, hmv, o]
          exact List.mem_append_right _ hx
        rw [hcol1] at hseen1_inv hseenOut1_inv
        dsimp only at hseen1_inv hseenOut1_inv
        obtain ⟨hout_res_eq, hout2_eq, -, -⟩ :=
          trace_eq_collectL1 enc red hencOut H ω.1.1 ω₁.1.1 ω.1.2.1 ω₁.1.2.1 Hout Hfib ω.2.1
            ω₁.2.1 ω₁.2.2 allOut hNoCol hChal₁ hSigOut₁ (next rep) tr1.2.2.2.2 seenOut1₁
            hseen1_inv hseenOut1_inv
            (fun sd hsd => hKdfAgree sd (fun heq => hnotSeed2 (heq ▸ hsd)))
            hOutSub2 hNoPre2
        have hnext_run : (next rep).run o = tr2.1 :=
          trace_result_indep_seen o (next rep) [] tr1.2.2.2.2
        have hfin_mem : enc.encodeOut (tr2.1.1, tr2.1.2.1.1) ∈ allOut := by
          rw [hallOut_eq]; simp
        have hQ : Q ω₁ := by
          dsimp only [Q, l1Win, translateTree]
          rw [hrun_t, hmv1]
          dsimp only
          rw [hrep_eq]
          rw [translateStrat_run_eq_collectL1]
          dsimp only
          rw [hout_res_eq]
          dsimp only [l2Win, Layer2Strategy.run] at hwin
          rw [hmv] at hwin
          dsimp only at hwin
          change rule m rep ((next rep).run o) ∧
            verifyWith c (checkSig o.HkdfSalt o.HkdfMask Hout o.Hsig rep) H (layer2Chal enc red Hout o.Hsig) (c.base.pk k)
              ((next rep).run o).1 ((next rep).run o).2.1 ((next rep).run o).2.2 = true at hwin
          rw [hnext_run] at hwin
          have hch := hChal₁_vec tr2.1.1 tr2.1.2.1.1 tr2.1.2.1.2 hfin_mem
          have hcm := hcheckMatch ω.1.1 ω₁.1.1 ω.1.2.1 ω₁.1.2.1 Hout Hfib ω.2.1 ω₁.2.1 ω₁.2.2 seed
            hnotHash hnotSeed hKdfAgree hChal₁ hSigOut₁
          change match a.run o with
            | .output m ρ g =>
              checkSig o.HkdfSalt o.HkdfMask Hout o.Hsig none (c.base.pk k) (m, ρ) (ω₁.2.2 (m, ρ)) g =
              checkL1 ω₁.1.1 ω₁.1.2.1 Hout Hfib ω₁.2.1 ω₁.2.2 none (c.base.pk k) (m, ρ) (ω₁.2.2 (m, ρ)) g
            | .request m next =>
              let ss : Fin E → S := fun e => o.HkdfSalt (seed, embedIdx e)
              let μs : Fin E → L := fun e => o.HkdfMask (seed, embedIdx e)
              let rep := spec.sign H (layer2Chal enc red Hout o.Hsig) k m ss μs
              let out := (next rep).run o
              checkSig o.HkdfSalt o.HkdfMask Hout o.Hsig rep (c.base.pk k) (out.1, out.2.1)
                (ω₁.2.2 (out.1, out.2.1)) out.2.2 =
              checkL1 ω₁.1.1 ω₁.1.2.1 Hout Hfib ω₁.2.1 ω₁.2.2 rep (c.base.pk k) (out.1, out.2.1)
                (ω₁.2.2 (out.1, out.2.1)) out.2.2 at hcm
          have hrun_o : a.run o = .request m next := by simp [Layer2Strategy.run, tr1, hmv]
          rw [hrun_o] at hcm
          dsimp only at hcm
          have hcm' : checkSig o.HkdfSalt o.HkdfMask Hout o.Hsig rep (c.base.pk k) (tr2.1.1, tr2.1.2.1)
                (ω₁.2.2 (tr2.1.1, tr2.1.2.1)) tr2.1.2.2 =
              checkL1 ω₁.1.1 ω₁.1.2.1 Hout Hfib ω₁.2.1 ω₁.2.2 rep (c.base.pk k) (tr2.1.1, tr2.1.2.1)
                (ω₁.2.2 (tr2.1.1, tr2.1.2.1)) tr2.1.2.2 := by
            simpa only [ss, μs, rep, hnext_run] using hcm
          refine ⟨hwin.1, ?_⟩
          unfold verifyWith at hwin ⊢
          rw [← hcm']
          simpa only [hch] using hwin.2
        have hcol : collectL1AllOut enc red spec H ω₁.1.1 ω₁.1.2.1 Hout Hfib ω₁.2.1 ω₁.2.2
            k ω₁.1.2.2.1 ω₁.1.2.2.2 a = allOut := by
          unfold collectL1AllOut
          rw [hcol1, hmv1]
          dsimp only
          rw [hrep_eq]
          rcases hcol2 : collectL1Strat enc red H ω₁.1.1 ω₁.1.2.1 Hout Hfib ω₁.2.1 ω₁.2.2
            seenOut1₁ (next rep) with ⟨out_c, out2_c, _⟩
          rw [hcol2] at hout_res_eq hout2_eq
          dsimp only at hout_res_eq hout2_eq ⊢
          rw [hout1_eq, hout2_eq, hout_res_eq, hss₁, hallOut_eq]
        exact ⟨hQ, hcol⟩
    refine ⟨hL1Out_and_Q.1, ?_⟩
    dsimp only [bwd]
    rw [hL1Out_and_Q.2]
    refine Prod.ext (swapKdf_involutive seed embedIdx ω.1) ?_
    refine swapSigChal_involutive enc hencSig Hout MS ?_ ω.2
    intro a' ha' b' hb' heq
    by_contra hne
    exact hNoCol (enc.encodeOut a') ha' (enc.encodeOut b') hb' (fun h => hne (hencOut h)) heq
  refine prEvent_uniformSample_le_of_inj P Q
    (fun x => ⟨fwd x.1, (hmain x.1 x.2).1⟩) ?_
  intro x y hxy
  apply Subtype.ext
  have hval : fwd x.1 = fwd y.1 := congrArg Subtype.val hxy
  calc x.1 = bwd (fwd x.1) := (hmain x.1 x.2).2.symm
    _ = bwd (fwd y.1) := congrArg bwd hval
    _ = y.1 := (hmain y.1 y.2).2

private theorem layer2_sim_lifted_step {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (hencOut : Function.Injective enc.encodeOut)
    (hencSig : Function.Injective enc.encodeSig)
    (rule : WinRule M (S × L) G)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    let l2Win (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
        (k : K) (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
        (seed : Seed) : Prop :=
      let chal := layer2Chal enc red o.Hout o.Hsig
      match a.run o with
      | .output m ρ g => c.verify o.H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let ss : Fin E → S := fun e => o.HkdfSalt (seed, embedIdx e)
        let μs : Fin E → L := fun e => o.HkdfMask (seed, embedIdx e)
        let rep := spec.sign o.H chal k m ss μs
        let out := (next rep).run o
        rule m rep out ∧ c.verify o.H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true
    let l2Bad (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
        (k : K) (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
        (seed : Seed) : Prop :=
      let tr := genTranscript enc red spec embedIdx o k seed a
      badHashTranscript enc o.Hout tr.2.1 tr.2.2 ∨ badSeedHit seed tr.1
    Pr{let H ← $ᵗ (X → V)
       let k ← c.base.keygen H
       let a ← adv (c.base.pk k)
       let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                      (OutPreimage → HashOut) × Seed ×
                      (SigPreimage → red.Fiber) × (SigPreimage → Scalar))}[
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1,
          Hsig := fun sp => red.lift (rest.2.2.2.2.1 sp) (rest.2.2.2.2.2 sp) }
      l2Win o k a rest.2.2.2.1 ∧ ¬ l2Bad o k a rest.2.2.2.1] ≤
    advWith c rule (fun H chal k m => do
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      return spec.sign H chal k m ss μs) (translateAdversary enc red adv) := by
  dsimp only
  have hL1_eq :
      advWith c rule (fun H chal k m => do
        let ss ← $ᵗ (Fin E → S)
        let μs ← $ᵗ (Fin E → L)
        return spec.sign H chal k m ss μs) (translateAdversary enc red adv) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
         let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
         let Hout ← $ᵗ (OutPreimage → HashOut)
         let Hfib ← $ᵗ (SigPreimage → red.Fiber)
         let HsigS ← $ᵗ (SigPreimage → Scalar)
         let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
         let ss ← $ᵗ (Fin E → S)
         let μs ← $ᵗ (Fin E → L)}[
        let t := translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS a
        match t.run H chal with
        | .output m ρ g => c.verify H chal (c.base.pk k) m ρ g = true
        | .request m next =>
          let rep := spec.sign H chal k m ss μs
          let out := (next rep).run H chal
          rule m rep out ∧ c.verify H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] := by
    unfold advWith translateAdversary winProbWith
    simp only [prEvent_norm]
    refine prEvent_bind_congr' ($ᵗ (X → V)) _ _ fun H => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → (Fin d → Scalar))) (c.base.keygen H)]
    refine prEvent_bind_congr' (c.base.keygen H) _ _ fun k => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → (Fin d → Scalar))) (adv (c.base.pk k))]
    refine prEvent_bind_congr' (adv (c.base.pk k)) _ _ fun a => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → (Fin d → Scalar))) ($ᵗ (Seed × KdfIdx → S))]
    refine prEvent_bind_congr' ($ᵗ (Seed × KdfIdx → S)) _ _ fun HkdfSalt => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → (Fin d → Scalar))) ($ᵗ (Seed × KdfIdx → L))]
    refine prEvent_bind_congr' ($ᵗ (Seed × KdfIdx → L)) _ _ fun HkdfMask => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → (Fin d → Scalar))) ($ᵗ (OutPreimage → HashOut))]
    refine prEvent_bind_congr' ($ᵗ (OutPreimage → HashOut)) _ _ fun Hout => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → (Fin d → Scalar))) ($ᵗ (SigPreimage → red.Fiber))]
    refine prEvent_bind_congr' ($ᵗ (SigPreimage → red.Fiber)) _ _ fun Hfib => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → (Fin d → Scalar))) ($ᵗ (SigPreimage → Scalar))]
    refine prEvent_bind_congr' ($ᵗ (SigPreimage → Scalar)) _ _ fun HsigS => ?_
    refine prEvent_bind_congr' ($ᵗ (M × (S × L) → (Fin d → Scalar))) _ _ fun chal => ?_
    cases hrun : (translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS a).run H chal with
    | output m ρ g =>
      symm
      calc _ = Pr{let _ ← $ᵗ (Fin E → S)}[c.verify H chal (c.base.pk k) m ρ g = true] :=
            pr_add_unused _ _
        _ = _ := by
            simpa using pr_add_unused (β := Fin E → S) (pure ())
              (fun _ => c.verify H chal (c.base.pk k) m ρ g = true)
    | request m next =>
      refine prEvent_bind_congr' _ _ _ fun ss => ?_
      exact SampleableType.prEvent_uniformSample_inst_irrel _ _ _
  rw [hL1_eq]
  refine prEvent_bind_mono' _ _ _ fun H _ =>
    prEvent_bind_mono' _ _ _ fun k _ =>
    prEvent_bind_mono' _ _ _ fun a _ =>
    layer2_sim_lifted_fixed c enc red hencOut hencSig
      (fun _ _ _ _ _ pk _ w g => c.check pk w g)
      (fun _ _ _ _ _ _ _ pk _ w g => c.check pk w g)
      rule spec embedIdx H k a (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by cases a.run _ <;> rfl)

/-- Generic Layer-2 simulation theorem (when `encodeOut` and `encodeSig` are injective),
    combining up-to-bad splitting, the adaptive `EvalTree` scalar-reduction hybrid, and
    the `swapKdf` + `swapSigChal` injection into Layer 1. -/
private theorem layer2_sim_gen {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (hencOut : Function.Injective enc.encodeOut)
    (hencSig : Function.Injective enc.encodeSig)
    (rule : WinRule M (S × L) G)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (budget : Layer2Budget)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (hb : Layer2BudgetOK adv budget) :
    Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
          (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
          (RawDigest := RawDigest) (S := S) (L := L)
       let k ← c.base.keygen o.H
       let a ← adv (c.base.pk k)
       let seed ← $ᵗ Seed}[
      let chal := layer2Chal enc red o.Hout o.Hsig
      match a.run o with
      | .output m ρ g => c.verify o.H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let ss : Fin E → S := fun e => o.HkdfSalt (seed, embedIdx e)
        let μs : Fin E → L := fun e => o.HkdfMask (seed, embedIdx e)
        let rep := spec.sign o.H chal k m ss μs
        let out := (next rep).run o
        rule m rep out ∧ c.verify o.H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] ≤
    advWith c rule (fun H chal k m => do
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      return spec.sign H chal k m ss μs) (translateAdversary enc red adv) +
    Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
          (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
          (RawDigest := RawDigest) (S := S) (L := L)
       let k ← c.base.keygen o.H
       let a ← adv (c.base.pk k)
       let seed ← $ᵗ Seed}[
      let tr := genTranscript enc red spec embedIdx o k seed a
      badHashTranscript enc o.Hout tr.2.1 tr.2.2] +
    Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
          (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
          (RawDigest := RawDigest) (S := S) (L := L)
       let k ← c.base.keygen o.H
       let a ← adv (c.base.pk k)
       let seed ← $ᵗ Seed}[
      badSeedHit seed (genTranscript enc red spec embedIdx o k seed a).1] +
    ((budget.qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias := by
  classical
  let l2Win (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
      (k : K) (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
      (seed : Seed) : Prop :=
    let chal := layer2Chal enc red o.Hout o.Hsig
    match a.run o with
    | .output m ρ g => c.verify o.H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let ss : Fin E → S := fun e => o.HkdfSalt (seed, embedIdx e)
      let μs : Fin E → L := fun e => o.HkdfMask (seed, embedIdx e)
      let rep := spec.sign o.H chal k m ss μs
      let out := (next rep).run o
      rule m rep out ∧ c.verify o.H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true
  let l2Bad (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
      (k : K) (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
      (seed : Seed) : Prop :=
    let tr := genTranscript enc red spec embedIdx o k seed a
    badHashTranscript enc o.Hout tr.2.1 tr.2.2 ∨ badSeedHit seed tr.1
  let l2Samp : ProbComp (Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L ×
      K × Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage × Seed) := do
    let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
      (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
      (RawDigest := RawDigest) (S := S) (L := L)
    let k ← c.base.keygen o.H
    let a ← adv (c.base.pk k)
    let seed ← $ᵗ Seed
    pure (o, k, a, seed)
  have hsplit :
      Pr{let z ← l2Samp}[l2Win z.1 z.2.1 z.2.2.1 z.2.2.2] ≤
      Pr{let z ← l2Samp}[l2Win z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ ¬ l2Bad z.1 z.2.1 z.2.2.1 z.2.2.2] +
      Pr{let z ← l2Samp}[
        let tr := genTranscript enc red spec embedIdx z.1 z.2.1 z.2.2.2 z.2.2.1
        badHashTranscript enc z.1.Hout tr.2.1 tr.2.2] +
      Pr{let z ← l2Samp}[
        badSeedHit z.2.2.2 (genTranscript enc red spec embedIdx z.1 z.2.1 z.2.2.2 z.2.2.1).1] := by
    have h1 := prEvent_le_prEvent_add_prEvent_and_not l2Samp
      (fun z => l2Win z.1 z.2.1 z.2.2.1 z.2.2.2) (fun z => l2Bad z.1 z.2.1 z.2.2.1 z.2.2.2)
    have h2 := prEvent_or_le l2Samp
      (fun z => let tr := genTranscript enc red spec embedIdx z.1 z.2.1 z.2.2.2 z.2.2.1
                badHashTranscript enc z.1.Hout tr.2.1 tr.2.2)
      (fun z => badSeedHit z.2.2.2 (genTranscript enc red spec embedIdx z.1 z.2.1 z.2.2.2 z.2.2.1).1)
    calc Pr{let z ← l2Samp}[l2Win z.1 z.2.1 z.2.2.1 z.2.2.2]
        ≤ Pr{let z ← l2Samp}[l2Bad z.1 z.2.1 z.2.2.1 z.2.2.2] +
          Pr{let z ← l2Samp}[l2Win z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ ¬ l2Bad z.1 z.2.1 z.2.2.1 z.2.2.2] := h1
      _ = Pr{let z ← l2Samp}[l2Win z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ ¬ l2Bad z.1 z.2.1 z.2.2.1 z.2.2.2] +
          Pr{let z ← l2Samp}[l2Bad z.1 z.2.1 z.2.2.1 z.2.2.2] := add_comm _ _
      _ ≤ _ := by
        rw [add_assoc]
        exact add_le_add le_rfl h2
  have hred :
      Pr{let z ← l2Samp}[l2Win z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ ¬ l2Bad z.1 z.2.1 z.2.2.1 z.2.2.2] ≤
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                        (OutPreimage → HashOut) × Seed ×
                        (SigPreimage → red.Fiber) × (SigPreimage → Scalar))}[
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1,
            Hsig := fun sp => red.lift (rest.2.2.2.2.1 sp) (rest.2.2.2.2.2 sp) }
        l2Win o k a rest.2.2.2.1 ∧ ¬ l2Bad o k a rest.2.2.2.1] +
      ((budget.qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias := by
    have hl2 :
        Pr{let z ← l2Samp}[l2Win z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ ¬ l2Bad z.1 z.2.1 z.2.2.1 z.2.2.2] =
        Pr{let H ← $ᵗ (X → V)
           let k ← c.base.keygen H
           let a ← adv (c.base.pk k)
           let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                          (OutPreimage → HashOut) × (SigPreimage → RawDigest) × Seed)}[
          let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
            { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
          l2Win o k a rest.2.2.2.2 ∧ ¬ l2Bad o k a rest.2.2.2.2] := by
      have hre := pr_layer2_base_reorder c adv
        (fun o k a seed => l2Win o k a seed ∧ ¬ l2Bad o k a seed)
      simpa only [l2Samp, prEvent_norm] using hre
    rw [hl2]
    let ε : ℝ≥0∞ := ((budget.qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias
    refine prEvent_bind_le_add ($ᵗ (X → V)) _ _ ε fun H _ => ?_
    refine prEvent_bind_le_add (c.base.keygen H) _ _ ε fun k _ => ?_
    refine prEvent_bind_le_add (adv (c.base.pk k)) _ _ ε fun a ha => ?_
    have hSigOK := (hb (c.base.pk k) a ha).2.2.2
    let eRaw : ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                (OutPreimage → HashOut) × (SigPreimage → RawDigest) × Seed) ≃
               ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (OutPreimage → HashOut) × Seed) ×
               (SigPreimage → RawDigest) :=
      { toFun := fun x => ((x.1, x.2.1, x.2.2.1, x.2.2.2.2), x.2.2.2.1)
        invFun := fun y => (y.1.1, y.1.2.1, y.1.2.2.1, y.2, y.1.2.2.2)
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl }
    let eLift : ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                 (OutPreimage → HashOut) × Seed ×
                 (SigPreimage → red.Fiber) × (SigPreimage → Scalar)) ≃
                ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (OutPreimage → HashOut) × Seed) ×
                ((SigPreimage → red.Fiber) × (SigPreimage → Scalar)) :=
      { toFun := fun x => ((x.1, x.2.1, x.2.2.1, x.2.2.2.1), x.2.2.2.2)
        invFun := fun y => (y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2, y.2)
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
    have heqRaw := SampleableType.prEvent_uniformSample_equiv eRaw
      (fun y =>
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := y.1.1, HkdfMask := y.1.2.1, Hout := y.1.2.2.1, Hsig := y.2 }
        l2Win o k a y.1.2.2.2 ∧ ¬ l2Bad o k a y.1.2.2.2)
    have heqLift := SampleableType.prEvent_uniformSample_equiv eLift
      (fun y =>
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := y.1.1, HkdfMask := y.1.2.1, Hout := y.1.2.2.1,
            Hsig := fun sp => red.lift (y.2.1 sp) (y.2.2 sp) }
        l2Win o k a y.1.2.2.2 ∧ ¬ l2Bad o k a y.1.2.2.2)
    refine le_of_eq_of_le heqRaw (le_of_le_of_eq ?_ (congrArg (· + ε) heqLift.symm))
    rw [SampleableType.prEvent_uniformSample_prod, SampleableType.prEvent_uniformSample_prod]
    refine prEvent_bind_le_add _ _ _ ε fun ⟨HkdfSalt, HkdfMask, Hout, seed⟩ _ => ?_
    rw [SampleableType.prEvent_uniformSample_prod]
    exact scalar_reduction_hybrid c enc red (fun _ _ pk _ w g => c.check pk w g)
      rule spec embedIdx H HkdfSalt HkdfMask Hout k seed a budget.qSig hSigOK
      (fun _ _ => by dsimp only; rcases a.trace _ [] with ⟨mv, _, _, _, _⟩; cases mv <;> intro _ <;> rfl)
  have hgoal_norm := layer2_sim_lifted_step c enc red hencOut hencSig rule spec embedIdx adv
  have hcomb :
      Pr{let z ← l2Samp}[l2Win z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ ¬ l2Bad z.1 z.2.1 z.2.2.1 z.2.2.2] ≤
      advWith c rule (fun H chal k m => do
        let ss ← $ᵗ (Fin E → S)
        let μs ← $ᵗ (Fin E → L)
        return spec.sign H chal k m ss μs) (translateAdversary enc red adv) +
      ((budget.qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias :=
    hred.trans (add_le_add hgoal_norm le_rfl)
  have hfinal := hsplit.trans (add_le_add (add_le_add hcomb le_rfl) le_rfl)
  have hreord :
      Pr{let z ← l2Samp}[l2Win z.1 z.2.1 z.2.2.1 z.2.2.2] ≤
      advWith c rule (fun H chal k m => do
        let ss ← $ᵗ (Fin E → S)
        let μs ← $ᵗ (Fin E → L)
        return spec.sign H chal k m ss μs) (translateAdversary enc red adv) +
      Pr{let z ← l2Samp}[
        let tr := genTranscript enc red spec embedIdx z.1 z.2.1 z.2.2.2 z.2.2.1
        badHashTranscript enc z.1.Hout tr.2.1 tr.2.2] +
      Pr{let z ← l2Samp}[
        badSeedHit z.2.2.2 (genTranscript enc red spec embedIdx z.1 z.2.1 z.2.2.2 z.2.2.1).1] +
      ((budget.qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias := by
    calc Pr{let z ← l2Samp}[l2Win z.1 z.2.1 z.2.2.1 z.2.2.2]
        ≤ advWith c rule (fun H chal k m => do
            let ss ← $ᵗ (Fin E → S)
            let μs ← $ᵗ (Fin E → L)
            return spec.sign H chal k m ss μs) (translateAdversary enc red adv) +
          ((budget.qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias +
          Pr{let z ← l2Samp}[
            let tr := genTranscript enc red spec embedIdx z.1 z.2.1 z.2.2.2 z.2.2.1
            badHashTranscript enc z.1.Hout tr.2.1 tr.2.2] +
          Pr{let z ← l2Samp}[
            badSeedHit z.2.2.2 (genTranscript enc red spec embedIdx z.1 z.2.1 z.2.2.2 z.2.2.1).1] :=
          hfinal
      _ = _ := by
          rw [add_right_comm (advWith _ _ _ _), add_right_comm (advWith _ _ _ _ + _)]
  simpa only [l2Samp, l2Win, prEvent_norm] using hreord

/-! ### 7. Generic `prBadHashTranscript` bound via `swapHsig` + non-repeating `OutTree` -/

/-- Non-repeating adaptive `Hout` query tree carrying the current bad-value list at each node. -/
private inductive OutTree (D A : Type) where
  | done
  | query (p : D) (badSet : List A) (next : A → OutTree D A)

private def OutTree.hits {D A : Type} (Hout : D → A) : OutTree D A → Prop
  | .done => False
  | .query p badSet next => Hout p ∈ badSet ∨ (next (Hout p)).hits Hout

private def OutTree.Fresh {D A : Type} : List D → OutTree D A → Prop
  | _, .done => True
  | avoid, .query p _badSet next => p ∉ avoid ∧ ∀ u, (next u).Fresh (p :: avoid)

private def OutTree.Bounded {D A : Type} : Nat → Nat → Nat → OutTree D A → Prop
  | _, _, _, .done => True
  | prev, rem, qSig, .query _ badSet next =>
    0 < rem ∧ badSet.length ≤ prev + qSig ∧ ∀ u, (next u).Bounded (prev + 1) (rem - 1) qSig

private theorem outTree_bounded_mono {D A : Type} {t : OutTree D A}
    {prev rem₁ rem₂ qSig : Nat} (hle : rem₁ ≤ rem₂) (hb : t.Bounded prev rem₁ qSig) :
    t.Bounded prev rem₂ qSig := by
  induction t generalizing prev rem₁ rem₂ with
  | done => trivial
  | query p badSet next ih =>
    obtain ⟨hpos, hlen, hnext⟩ := hb
    exact ⟨by omega, hlen, fun u => ih u (by omega) (hnext u)⟩

private theorem outTree_hits_update_of_fresh {D A : Type} [DecidableEq D]
    (t : OutTree D A) (avoid : List D) (hfresh : t.Fresh avoid)
    (Hout : D → A) (p₀ : D) (hp₀ : p₀ ∈ avoid) (u : A) :
    t.hits (Function.update Hout p₀ u) ↔ t.hits Hout := by
  induction t generalizing avoid with
  | done => rfl
  | query p badSet next ih =>
    obtain ⟨hp_not, hnext⟩ := hfresh
    have hne : p ≠ p₀ := fun h => hp_not (h ▸ hp₀)
    simp only [OutTree.hits, Function.update_of_ne hne]
    exact or_congr_right (ih (Hout p) (p :: avoid) (hnext (Hout p)) (List.mem_cons_of_mem p hp₀))

private theorem outTree_hits_le {D A : Type}
    [Fintype D] [DecidableEq D] [Fintype A] [SampleableType A]
    (t : OutTree D A) (avoid : List D) (prev rem qSig : Nat)
    (hfresh : t.Fresh avoid) (hb : t.Bounded prev rem qSig) :
    Pr{let Hout ← $ᵗ (D → A)}[t.hits Hout] ≤
      ((∑ k ∈ Finset.range rem, (prev + k + qSig) : ℕ) : ℝ≥0∞) / Fintype.card A := by
  induction t generalizing avoid prev rem with
  | done =>
    simp [OutTree.hits]
  | query p badSet next ih =>
    obtain ⟨hp_not, hfresh_next⟩ := hfresh
    obtain ⟨hpos, hlen, hb_next⟩ := hb
    obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
    rw [prEvent_uniformTable_update (R := fun _ => A) p]
    have hiff : ∀ (u : A) (Hout : D → A),
        (OutTree.query p badSet next).hits (Function.update Hout p u) ↔
          u ∈ badSet ∨ (next u).hits Hout := by
      intro u Hout
      simp only [OutTree.hits, Function.update_self]
      exact or_congr_right (outTree_hits_update_of_fresh (next u) (p :: avoid)
        (hfresh_next u) Hout p List.mem_cons_self u)
    have heq :
        Pr{let u ← $ᵗ A; let Hout ← $ᵗ (D → A)}[
          (OutTree.query p badSet next).hits (Function.update Hout p u)] =
        Pr{let u ← $ᵗ A; let Hout ← $ᵗ (D → A)}[u ∈ badSet ∨ (next u).hits Hout] :=
      prEvent_bind_congr' ($ᵗ A) _ _ fun u => prEvent_iff _ _ _ (hiff u)
    rw [heq]
    have hor :
        Pr{let u ← $ᵗ A; let Hout ← $ᵗ (D → A)}[u ∈ badSet ∨ (next u).hits Hout] ≤
        Pr{let u ← $ᵗ A}[u ∈ badSet] +
        Pr{let u ← $ᵗ A; let Hout ← $ᵗ (D → A)}[(next u).hits Hout] := by
      have h := prEvent_or_le (do let u ← $ᵗ A; let Hout ← $ᵗ (D → A); pure (u, Hout) : ProbComp _)
        (fun z => z.1 ∈ badSet) (fun z => (next z.1).hits z.2)
      simpa only [prEvent_norm, pr_add_unused] using h
    have h1 : Pr{let u ← $ᵗ A}[u ∈ badSet] ≤ ((prev + qSig : ℕ) : ℝ≥0∞) / Fintype.card A :=
      (SampleableType.prEvent_uniformSample_mem_le badSet).trans (by gcongr)
    have h2 : Pr{let u ← $ᵗ A; let Hout ← $ᵗ (D → A)}[(next u).hits Hout] ≤
        ((∑ k ∈ Finset.range r, (prev + 1 + k + qSig) : ℕ) : ℝ≥0∞) / Fintype.card A :=
      prEvent_bind_le' ($ᵗ A) _ _ fun u _ => ih u (p :: avoid) (prev + 1) r (hfresh_next u) (hb_next u)
    refine hor.trans ((add_le_add h1 h2).trans ?_)
    rw [← ENNReal.add_div]
    have hsum : (prev + qSig) + ∑ k ∈ Finset.range r, (prev + 1 + k + qSig) =
        ∑ k ∈ Finset.range (r + 1), (prev + k + qSig) := by
      rw [Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by omega
    exact le_of_eq (by rw [← Nat.cast_add, hsum])

/-- Extract the unique `h : HashOut` from a canonical fixed-vault `SigPreimage`
    `encodeSig (i, h, lt)` (or `[]` if non-canonical). -/
private noncomputable def sigHashOf {d : Nat}
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d) (sp : SigPreimage) :
    List HashOut :=
  open Classical in
  if h : ∃ (i : Fin d) (h₀ : HashOut) (lt' : L), enc.encodeSig (i, h₀, lt') = sp then
    [h.choose_spec.choose]
  else []

private theorem sigHashOf_length_le {d : Nat}
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d) (sp : SigPreimage) :
    (sigHashOf enc sp).length ≤ 1 := by
  classical
  unfold sigHashOf
  split_ifs <;> simp

private theorem mem_sigHashOf_of_encodeSig {d : Nat}
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (hencSig : Function.Injective enc.encodeSig)
    (i : Fin d) (h : HashOut) (lt' : L) (sp : SigPreimage)
    (heq : enc.encodeSig (i, h, lt') = sp) :
    h ∈ sigHashOf enc sp := by
  classical
  unfold sigHashOf
  have hex : ∃ (i₁ : Fin d) (h₁ : HashOut) (lt₁ : L), enc.encodeSig (i₁, h₁, lt₁) = sp :=
    ⟨i, h, lt', heq⟩
  simp only [hex, ↓reduceDIte, List.mem_singleton]
  have hspec := hex.choose_spec.choose_spec.choose_spec
  have hinj := hencSig (heq.trans hspec.symm)
  simp only [Prod.mk.injEq] at hinj
  exact hinj.2.1

private def queryOut [DecidableEq OutPreimage]
    (p : OutPreimage) (cache : List (OutPreimage × HashOut)) (sigH : List HashOut)
    (cont : HashOut → List (OutPreimage × HashOut) → OutTree OutPreimage HashOut) :
    OutTree OutPreimage HashOut :=
  match cache.lookup p with
  | some h => cont h cache
  | none => .query p (cache.map Prod.snd ++ sigH) fun h => cont h ((p, h) :: cache)

private def queryOutList [DecidableEq OutPreimage] :
    List OutPreimage → List (OutPreimage × HashOut) → List HashOut → OutTree OutPreimage HashOut
  | [], _, _ => .done
  | p :: ps, cache, sigH =>
    queryOut p cache sigH fun _ cache' => queryOutList ps cache' sigH

/-- Involutive exchange of raw `Hsig : SigPreimage → RawDigest` on unqueried honest
    `OutPreimage`s with `freshRow : OutPreimage → L → Fin d → RawDigest`, for fixed
    `(H, HkdfSalt, HkdfMask, k, a, seed, Hout)`. -/
private noncomputable def swapHsig {d : Nat}
    [DecidableEq OutPreimage] [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut) (seed : Seed)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (x : (SigPreimage → RawDigest) × (OutPreimage → L → Fin d → RawDigest)) :
    (SigPreimage → RawDigest) × (OutPreimage → L → Fin d → RawDigest) :=
  open Classical in
  let (Hsig, freshRow) := x
  let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
    { H, HkdfSalt, HkdfMask, Hout, Hsig }
  let (mv, _, out1, sig1, seen1) := a.trace o []
  match mv with
  | .output _ _ _ => (Hsig, freshRow)
  | .request m _ =>
    let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
    let honestP : Fin E → OutPreimage := fun e => enc.encodeOut (m, spec.saltOf ss e)
    let U : Set OutPreimage := {p | (∃ e : Fin E, honestP e = p) ∧ p ∉ out1}
    let CanSwap : Prop :=
      (∀ p₁ ∈ U, ∀ p₂ ∈ U, p₁ ≠ p₂ → Hout p₁ ≠ Hout p₂) ∧
      (∀ p ∈ U, Hout p ∉ seen1) ∧
      (∀ p ∈ U, ∀ y ∈ sig1, ∀ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) ≠ y.1)
    if CanSwap then
      (fun sp =>
        if h : ∃ p ∈ U, ∃ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) = sp then
          freshRow h.choose h.choose_spec.2.choose_spec.choose h.choose_spec.2.choose
        else Hsig sp,
       fun p lt i =>
        if p ∈ U then Hsig (enc.encodeSig (i, Hout p, lt)) else freshRow p lt i)
    else (Hsig, freshRow)

private theorem trace_congr_sig {α : Type}
    (o₁ o₂ : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
    (hH : o₁.H = o₂.H) (hSalt : o₁.HkdfSalt = o₂.HkdfSalt) (hMask : o₁.HkdfMask = o₂.HkdfMask)
    (hOut : o₁.Hout = o₂.Hout)
    (seen : List HashOut)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
    (hsig : ∀ y ∈ (st.trace o₁ seen).2.2.2.1, o₁.Hsig y.1 = o₂.Hsig y.1) :
    st.trace o₁ seen = st.trace o₂ seen := by
  induction st generalizing seen with
  | done out => rfl
  | hash x next ih =>
    simp only [Layer2Strategy.trace] at hsig ⊢
    rw [← hH]
    exact ih (o₁.H x) seen hsig
  | kdfSalt sd idx next ih =>
    simp only [Layer2Strategy.trace] at hsig ⊢
    rw [← hSalt]
    rw [ih (o₁.HkdfSalt (sd, idx)) seen hsig]
  | kdfMask sd idx next ih =>
    simp only [Layer2Strategy.trace] at hsig ⊢
    rw [← hMask]
    rw [ih (o₁.HkdfMask (sd, idx)) seen hsig]
  | hashOut p next ih =>
    simp only [Layer2Strategy.trace] at hsig ⊢
    rw [← hOut]
    rw [ih (o₁.Hout p) (o₁.Hout p :: seen) hsig]
  | hashSig sp next ih =>
    simp only [Layer2Strategy.trace] at hsig ⊢
    have hsp := hsig (sp, seen) List.mem_cons_self
    rw [← hsp]
    rw [ih (o₁.Hsig sp) seen (fun y hy => hsig y (List.mem_cons_of_mem _ hy))]

private theorem swapHsig_involutive {d : Nat}
    [DecidableEq OutPreimage] [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (hencSig : Function.Injective enc.encodeSig)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut) (seed : Seed)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    Function.Involutive (swapHsig enc spec embedIdx H HkdfSalt HkdfMask Hout seed a) := by
  classical
  rintro ⟨Hsig, freshRow⟩
  let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
    { H, HkdfSalt, HkdfMask, Hout, Hsig }
  rcases htr : a.trace o [] with ⟨mv, kdf1, out1, sig1, seen1⟩
  cases mv with
  | output m ρ g =>
    have e : swapHsig enc spec embedIdx H HkdfSalt HkdfMask Hout seed a (Hsig, freshRow) =
        (Hsig, freshRow) := by
      dsimp only [swapHsig]
      rw [htr]
    rw [e, e]
  | request m next =>
    let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
    let honestP : Fin E → OutPreimage := fun e => enc.encodeOut (m, spec.saltOf ss e)
    let U : Set OutPreimage := {p | (∃ e : Fin E, honestP e = p) ∧ p ∉ out1}
    let CanSwap : Prop :=
      (∀ p₁ ∈ U, ∀ p₂ ∈ U, p₁ ≠ p₂ → Hout p₁ ≠ Hout p₂) ∧
      (∀ p ∈ U, Hout p ∉ seen1) ∧
      (∀ p ∈ U, ∀ y ∈ sig1, ∀ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) ≠ y.1)
    by_cases hcan : CanSwap
    · let Hsig' : SigPreimage → RawDigest := fun sp =>
        if h : ∃ p ∈ U, ∃ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) = sp then
          freshRow h.choose h.choose_spec.2.choose_spec.choose h.choose_spec.2.choose
        else Hsig sp
      let freshRow' : OutPreimage → L → Fin d → RawDigest := fun p lt i =>
        if p ∈ U then Hsig (enc.encodeSig (i, Hout p, lt)) else freshRow p lt i
      have e1 : swapHsig enc spec embedIdx H HkdfSalt HkdfMask Hout seed a (Hsig, freshRow) =
          (Hsig', freshRow') := by
        dsimp only [swapHsig]
        rw [htr]
        exact ite_eq_left hcan
      let o' : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt, HkdfMask, Hout, Hsig := Hsig' }
      have htr_eq : a.trace o [] = a.trace o' [] := by
        refine trace_congr_sig o o' rfl rfl rfl rfl [] a fun y hy => ?_
        rw [htr] at hy
        dsimp only [o, o', Hsig']
        have hnot : ¬ ∃ p ∈ U, ∃ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) = y.1 := by
          rintro ⟨p, hp, i, lt, heq⟩
          exact hcan.2.2 p hp y hy i lt heq
        simp [hnot]
      have e2 : swapHsig enc spec embedIdx H HkdfSalt HkdfMask Hout seed a (Hsig', freshRow') =
          (fun sp =>
            if h : ∃ p ∈ U, ∃ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) = sp then
              freshRow' h.choose h.choose_spec.2.choose_spec.choose h.choose_spec.2.choose
            else Hsig' sp,
           fun p lt i =>
            if p ∈ U then Hsig' (enc.encodeSig (i, Hout p, lt)) else freshRow' p lt i) := by
        dsimp only [swapHsig]
        rw [show a.trace o' [] = (Layer2Move.request m next, kdf1, out1, sig1, seen1) from htr_eq.symm.trans htr]
        exact ite_eq_left hcan
      rw [e1, e2]
      refine Prod.ext (funext fun sp => ?_) (funext fun p => funext fun lt => funext fun i => ?_)
      · dsimp only
        by_cases h : ∃ p ∈ U, ∃ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) = sp
        · simp only [h, ↓reduceDIte, freshRow', h.choose_spec.1, ↓reduceIte]
          exact congrArg Hsig h.choose_spec.2.choose_spec.choose_spec
        · simp only [h, ↓reduceDIte, Hsig']
      · dsimp only
        by_cases hp : p ∈ U
        · have hex : ∃ p' ∈ U, ∃ (i' : Fin d) (lt' : L),
              enc.encodeSig (i', Hout p', lt') = enc.encodeSig (i, Hout p, lt) :=
            ⟨p, hp, i, lt, rfl⟩
          simp only [hp, ↓reduceIte, Hsig', hex, ↓reduceDIte]
          have hs := hencSig hex.choose_spec.2.choose_spec.choose_spec
          simp only [Prod.mk.injEq] at hs
          have hp_eq : hex.choose = p := by
            by_contra hne
            exact hcan.1 hex.choose hex.choose_spec.1 p hp hne hs.2.1
          exact congrArg (fun x : OutPreimage × L × Fin d => freshRow x.1 x.2.1 x.2.2)
            (show (hex.choose, hex.choose_spec.2.choose_spec.choose, hex.choose_spec.2.choose) =
                (p, lt, i) from Prod.ext hp_eq (Prod.ext hs.2.2 hs.1))
        · simp only [hp, ↓reduceIte, freshRow']
    · have e : swapHsig enc spec embedIdx H HkdfSalt HkdfMask Hout seed a (Hsig, freshRow) =
          (Hsig, freshRow) := by
        dsimp only [swapHsig]
        rw [htr]
        exact ite_eq_right hcan
      rw [e, e]

private noncomputable def buildPhase2Tree {d : Nat} [DecidableEq OutPreimage]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hsig : SigPreimage → RawDigest) (freshRow : OutPreimage → L → Fin d → RawDigest)
    (U_list : List OutPreimage) :
    Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L (M × (S × L) × G) →
    List (OutPreimage × HashOut) → List HashOut → OutTree OutPreimage HashOut
  | .done out, cache, sigH =>
      queryOut (enc.encodeOut (out.1, out.2.1.1)) cache sigH fun _ cache' =>
        queryOutList U_list cache' sigH
  | .hash x next, cache, sigH =>
      buildPhase2Tree enc H HkdfSalt HkdfMask Hsig freshRow U_list (next (H x)) cache sigH
  | .kdfSalt sd idx next, cache, sigH =>
      buildPhase2Tree enc H HkdfSalt HkdfMask Hsig freshRow U_list
        (next (HkdfSalt (sd, idx))) cache sigH
  | .kdfMask sd idx next, cache, sigH =>
      buildPhase2Tree enc H HkdfSalt HkdfMask Hsig freshRow U_list
        (next (HkdfMask (sd, idx))) cache sigH
  | .hashOut p next, cache, sigH =>
      queryOut p cache sigH fun h cache' =>
        buildPhase2Tree enc H HkdfSalt HkdfMask Hsig freshRow U_list (next h) cache' sigH
  | .hashSig sp next, cache, sigH =>
      open Classical in
      let w :=
        if hq : ∃ (p : OutPreimage) (i : Fin d) (h : HashOut) (lt : L),
            p ∈ U_list ∧ cache.lookup p = some h ∧ enc.encodeSig (i, h, lt) = sp then
          freshRow hq.choose hq.choose_spec.choose_spec.choose_spec.choose hq.choose_spec.choose
        else Hsig sp
      buildPhase2Tree enc H HkdfSalt HkdfMask Hsig freshRow U_list
        (next w) cache (sigHashOf enc sp ++ sigH)

private noncomputable def buildPhase1Tree {d : Nat} [DecidableEq OutPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hsig : SigPreimage → RawDigest) (freshRow : OutPreimage → L → Fin d → RawDigest)
    (k : K) (seed : Seed) :
    Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage →
    List (OutPreimage × HashOut) → List HashOut → OutTree OutPreimage HashOut
  | .done (.output m ρ _), cache, sigH =>
      queryOut (enc.encodeOut (m, ρ.1)) cache sigH fun _ _ => .done
  | .done (.request m next), cache, sigH =>
      let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
      let μs : Fin E → L := fun e => HkdfMask (seed, embedIdx e)
      let honestP : Fin E → OutPreimage := fun e => enc.encodeOut (m, spec.saltOf ss e)
      let out1Keys := cache.map Prod.fst
      let U_list := (List.ofFn honestP).filter (fun p => p ∉ out1Keys)
      let chalIdeal : M × (S × L) → (Fin d → Scalar) := fun l i =>
        let p := enc.encodeOut (l.1, l.2.1)
        red.reduce (match cache.lookup p with
          | some h => Hsig (enc.encodeSig (i, h, l.2.2))
          | none => freshRow p l.2.2 i)
      let rep := spec.sign H chalIdeal k m ss μs
      buildPhase2Tree enc H HkdfSalt HkdfMask Hsig freshRow U_list (next rep) cache sigH
  | .hash x next, cache, sigH =>
      buildPhase1Tree enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed
        (next (H x)) cache sigH
  | .kdfSalt sd idx next, cache, sigH =>
      buildPhase1Tree enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed
        (next (HkdfSalt (sd, idx))) cache sigH
  | .kdfMask sd idx next, cache, sigH =>
      buildPhase1Tree enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed
        (next (HkdfMask (sd, idx))) cache sigH
  | .hashOut p next, cache, sigH =>
      queryOut p cache sigH fun h cache' =>
        buildPhase1Tree enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed
          (next h) cache' sigH
  | .hashSig sp next, cache, sigH =>
      buildPhase1Tree enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed
        (next (Hsig sp)) cache (sigHashOf enc sp ++ sigH)

private theorem queryOut_fresh [DecidableEq OutPreimage]
    (p : OutPreimage) (cache : List (OutPreimage × HashOut)) (sigH : List HashOut)
    (cont : HashOut → List (OutPreimage × HashOut) → OutTree OutPreimage HashOut)
    (h1 : ∀ h, cache.lookup p = some h → (cont h cache).Fresh (cache.map Prod.fst))
    (h2 : cache.lookup p = none → ∀ h, (cont h ((p, h) :: cache)).Fresh (p :: cache.map Prod.fst)) :
    (queryOut p cache sigH cont).Fresh (cache.map Prod.fst) := by
  unfold queryOut
  cases hl : cache.lookup p with
  | some h => exact h1 h hl
  | none => exact ⟨not_mem_fst_of_lookup_eq_none_gen hl, h2 hl⟩

private theorem queryOut_bounded [DecidableEq OutPreimage]
    (p : OutPreimage) (cache : List (OutPreimage × HashOut)) (sigH : List HashOut)
    (cont : HashOut → List (OutPreimage × HashOut) → OutTree OutPreimage HashOut)
    (rem qSig : Nat) (hsig : sigH.length ≤ qSig)
    (h1 : ∀ h, cache.lookup p = some h → (cont h cache).Bounded cache.length rem qSig)
    (h2 : cache.lookup p = none →
      ∀ h, (cont h ((p, h) :: cache)).Bounded (cache.length + 1) rem qSig) :
    (queryOut p cache sigH cont).Bounded cache.length (rem + 1) qSig := by
  unfold queryOut
  cases hl : cache.lookup p with
  | some h => exact outTree_bounded_mono (Nat.le_succ rem) (h1 h hl)
  | none =>
    refine ⟨Nat.succ_pos rem, ?_, fun h => h2 hl h⟩
    simp only [List.length_append, List.length_map]
    omega

private theorem queryOutList_fresh [DecidableEq OutPreimage]
    (ps : List OutPreimage) (cache : List (OutPreimage × HashOut)) (sigH : List HashOut) :
    (queryOutList ps cache sigH).Fresh (cache.map Prod.fst) := by
  induction ps generalizing cache with
  | nil => trivial
  | cons p ps ih =>
    exact queryOut_fresh p cache sigH _ (fun _ _ => ih cache) (fun _ h => ih ((p, h) :: cache))

private theorem queryOutList_bounded [DecidableEq OutPreimage]
    (ps : List OutPreimage) (cache : List (OutPreimage × HashOut)) (sigH : List HashOut)
    (qSig : Nat) (hsig : sigH.length ≤ qSig) :
    (queryOutList ps cache sigH).Bounded cache.length ps.length qSig := by
  induction ps generalizing cache with
  | nil => trivial
  | cons p ps ih =>
    exact queryOut_bounded p cache sigH _ ps.length qSig hsig
      (fun _ _ => ih cache) (fun _ h => ih ((p, h) :: cache))

private theorem buildPhase2Tree_fresh {d : Nat} [DecidableEq OutPreimage]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hsig : SigPreimage → RawDigest) (freshRow : OutPreimage → L → Fin d → RawDigest)
    (U_list : List OutPreimage)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L (M × (S × L) × G))
    (cache : List (OutPreimage × HashOut)) (sigH : List HashOut) :
    (buildPhase2Tree enc H HkdfSalt HkdfMask Hsig freshRow U_list st cache sigH).Fresh
      (cache.map Prod.fst) := by
  induction st generalizing cache sigH with
  | done out =>
    exact queryOut_fresh _ cache sigH _
      (fun _ _ => queryOutList_fresh U_list cache sigH)
      (fun _ h => queryOutList_fresh U_list ((_, h) :: cache) sigH)
  | hash x next ih => exact ih (H x) cache sigH
  | kdfSalt sd idx next ih => exact ih (HkdfSalt (sd, idx)) cache sigH
  | kdfMask sd idx next ih => exact ih (HkdfMask (sd, idx)) cache sigH
  | hashOut p next ih =>
    exact queryOut_fresh p cache sigH _
      (fun h _ => ih h cache sigH) (fun _ h => ih h ((p, h) :: cache) sigH)
  | hashSig sp next ih => exact ih _ cache _

private theorem buildPhase2Tree_bounded {d : Nat} [DecidableEq OutPreimage]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hsig : SigPreimage → RawDigest) (freshRow : OutPreimage → L → Fin d → RawDigest)
    (U_list : List OutPreimage)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L (M × (S × L) × G))
    (qOut qSigRem qSig : Nat)
    (hOut : st.OutWithin (fun _ _ => True) qOut)
    (hSig : st.SigWithin (fun _ _ => True) qSigRem)
    (cache : List (OutPreimage × HashOut)) (sigH : List HashOut)
    (hsigLen : sigH.length + qSigRem ≤ qSig) :
    (buildPhase2Tree enc H HkdfSalt HkdfMask Hsig freshRow U_list st cache sigH).Bounded
      cache.length (qOut + U_list.length + 1) qSig := by
  induction st generalizing qOut qSigRem cache sigH with
  | done out =>
    have hq : U_list.length + 1 ≤ qOut + U_list.length + 1 := by omega
    refine outTree_bounded_mono hq ?_
    exact queryOut_bounded _ cache sigH _ U_list.length qSig (by omega)
      (fun _ _ => queryOutList_bounded U_list cache sigH qSig (by omega))
      (fun _ h => queryOutList_bounded U_list ((_, h) :: cache) sigH qSig (by omega))
  | hash x next ih =>
    cases hOut with | hash _ _ _ ho =>
    cases hSig with | hash _ _ _ hs =>
    exact ih (H x) qOut qSigRem (ho _) (hs _) cache sigH hsigLen
  | kdfSalt sd idx next ih =>
    cases hOut with | kdfSalt _ _ _ _ ho =>
    cases hSig with | kdfSalt _ _ _ _ hs =>
    exact ih (HkdfSalt (sd, idx)) qOut qSigRem (ho _) (hs _) cache sigH hsigLen
  | kdfMask sd idx next ih =>
    cases hOut with | kdfMask _ _ _ _ ho =>
    cases hSig with | kdfMask _ _ _ _ hs =>
    exact ih (HkdfMask (sd, idx)) qOut qSigRem (ho _) (hs _) cache sigH hsigLen
  | hashOut p next ih =>
    cases hOut with | hashOut _ _ q' ho =>
    cases hSig with | hashOut _ _ _ hs =>
    have heq : q' + 1 + U_list.length + 1 = (q' + U_list.length + 1) + 1 := by omega
    rw [heq]
    exact queryOut_bounded p cache sigH _ (q' + U_list.length + 1) qSig (by omega)
      (fun h _ => ih h q' qSigRem (ho h) (hs h) cache sigH hsigLen)
      (fun _ h => ih h q' qSigRem (ho h) (hs h) ((p, h) :: cache) sigH hsigLen)
  | hashSig sp next ih =>
    cases hOut with | hashSig _ _ _ ho =>
    cases hSig with | hashSig _ _ s' hs =>
    have h1 := sigHashOf_length_le enc sp
    exact ih _ qOut s' (ho _) (hs _) cache (sigHashOf enc sp ++ sigH)
      (by simp only [List.length_append]; omega)

private theorem buildPhase1Tree_fresh {d : Nat} [DecidableEq OutPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hsig : SigPreimage → RawDigest) (freshRow : OutPreimage → L → Fin d → RawDigest)
    (k : K) (seed : Seed)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (cache : List (OutPreimage × HashOut)) (sigH : List HashOut) :
    (buildPhase1Tree enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed a cache sigH).Fresh
      (cache.map Prod.fst) := by
  induction a generalizing cache sigH with
  | done mv =>
    cases mv with
    | output m ρ g =>
      exact queryOut_fresh _ cache sigH _ (fun _ _ => trivial) (fun _ _ => trivial)
    | request m next =>
      exact buildPhase2Tree_fresh enc H HkdfSalt HkdfMask Hsig freshRow _ _ cache sigH
  | hash x next ih => exact ih (H x) cache sigH
  | kdfSalt sd idx next ih => exact ih (HkdfSalt (sd, idx)) cache sigH
  | kdfMask sd idx next ih => exact ih (HkdfMask (sd, idx)) cache sigH
  | hashOut p next ih =>
    exact queryOut_fresh p cache sigH _
      (fun h _ => ih h cache sigH) (fun _ h => ih h ((p, h) :: cache) sigH)
  | hashSig sp next ih => exact ih (Hsig sp) cache _

private theorem buildPhase1Tree_bounded {d : Nat} [DecidableEq OutPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hsig : SigPreimage → RawDigest) (freshRow : OutPreimage → L → Fin d → RawDigest)
    (k : K) (seed : Seed)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (qOut qSigRem qSig : Nat)
    (hOut : a.OutWithin Layer2Move.OutWithin qOut)
    (hSig : a.SigWithin Layer2Move.SigWithin qSigRem)
    (cache : List (OutPreimage × HashOut)) (sigH : List HashOut)
    (hsigLen : sigH.length + qSigRem ≤ qSig) :
    (buildPhase1Tree enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed a cache sigH).Bounded
      cache.length (qOut + E + 1) qSig := by
  induction a generalizing qOut qSigRem cache sigH with
  | done mv =>
    cases hOut with | done _ _ ho =>
    cases hSig with | done _ _ hs =>
    cases mv with
    | output m ρ g =>
      have hle : 1 ≤ qOut + E + 1 := by omega
      refine outTree_bounded_mono hle ?_
      exact queryOut_bounded _ cache sigH _ 0 qSig (by omega)
        (fun _ _ => trivial) (fun _ _ => trivial)
    | request m next =>
      let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
      let honestP : Fin E → OutPreimage := fun e => enc.encodeOut (m, spec.saltOf ss e)
      let U_list := (List.ofFn honestP).filter (fun p => p ∉ cache.map Prod.fst)
      have hUlen : U_list.length ≤ E := by
        calc U_list.length ≤ (List.ofFn honestP).length := List.length_filter_le _ _
          _ = E := List.length_ofFn
      refine outTree_bounded_mono (by omega : qOut + U_list.length + 1 ≤ qOut + E + 1) ?_
      exact buildPhase2Tree_bounded enc H HkdfSalt HkdfMask Hsig freshRow U_list _
        qOut qSigRem qSig (ho _) (hs _) cache sigH hsigLen
  | hash x next ih =>
    cases hOut with | hash _ _ _ ho =>
    cases hSig with | hash _ _ _ hs =>
    exact ih (H x) qOut qSigRem (ho _) (hs _) cache sigH hsigLen
  | kdfSalt sd idx next ih =>
    cases hOut with | kdfSalt _ _ _ _ ho =>
    cases hSig with | kdfSalt _ _ _ _ hs =>
    exact ih (HkdfSalt (sd, idx)) qOut qSigRem (ho _) (hs _) cache sigH hsigLen
  | kdfMask sd idx next ih =>
    cases hOut with | kdfMask _ _ _ _ ho =>
    cases hSig with | kdfMask _ _ _ _ hs =>
    exact ih (HkdfMask (sd, idx)) qOut qSigRem (ho _) (hs _) cache sigH hsigLen
  | hashOut p next ih =>
    cases hOut with | hashOut _ _ q' ho =>
    cases hSig with | hashOut _ _ _ hs =>
    have heq : q' + 1 + E + 1 = (q' + E + 1) + 1 := by omega
    rw [heq]
    exact queryOut_bounded p cache sigH _ (q' + E + 1) qSig (by omega)
      (fun h _ => ih h q' qSigRem (ho h) (hs h) cache sigH hsigLen)
      (fun _ h => ih h q' qSigRem (ho h) (hs h) ((p, h) :: cache) sigH hsigLen)
  | hashSig sp next ih =>
    cases hOut with | hashSig _ _ _ ho =>
    cases hSig with | hashSig _ _ s' hs =>
    have h1 := sigHashOf_length_le enc sp
    exact ih (Hsig sp) qOut s' (ho _) (hs _) cache (sigHashOf enc sp ++ sigH)
      (by simp only [List.length_append]; omega)

private def CacheGood (Hout : OutPreimage → HashOut) (cache : List (OutPreimage × HashOut)) : Prop :=
  (∀ p h, (p, h) ∈ cache → Hout p = h) ∧
  (∀ p₁ ∈ cache.map Prod.fst, ∀ p₂ ∈ cache.map Prod.fst, p₁ ≠ p₂ → Hout p₁ ≠ Hout p₂)

private theorem cache_lookup_eq_some [DecidableEq OutPreimage]
    {Hout : OutPreimage → HashOut} {cache : List (OutPreimage × HashOut)}
    (hgood : CacheGood Hout cache) {p : OutPreimage} {h : HashOut}
    (hl : cache.lookup p = some h) :
    p ∈ cache.map Prod.fst ∧ Hout p = h := by
  have hmem := mem_of_lookup_eq_some_gen hl
  exact ⟨List.mem_map.mpr ⟨(p, h), hmem, rfl⟩, hgood.1 p h hmem⟩

private theorem cache_lookup_none_not_mem [DecidableEq OutPreimage]
    {cache : List (OutPreimage × HashOut)} {p : OutPreimage}
    (hl : cache.lookup p = none) : p ∉ cache.map Prod.fst :=
  not_mem_fst_of_lookup_eq_none_gen hl

private theorem cache_lookup_some_of_mem [DecidableEq OutPreimage]
    {Hout : OutPreimage → HashOut} {cache : List (OutPreimage × HashOut)}
    (hgood : CacheGood Hout cache) {p : OutPreimage} (hp : p ∈ cache.map Prod.fst) :
    cache.lookup p = some (Hout p) := by
  cases hl : cache.lookup p with
  | none => exact absurd hp (cache_lookup_none_not_mem hl)
  | some h => rw [(cache_lookup_eq_some hgood hl).2]

private theorem queryOut_not_hits [DecidableEq OutPreimage]
    (Hout : OutPreimage → HashOut)
    (p : OutPreimage) (cache : List (OutPreimage × HashOut)) (sigH : List HashOut)
    (cont : HashOut → List (OutPreimage × HashOut) → OutTree OutPreimage HashOut)
    (hgood : CacheGood Hout cache)
    (hnh : ¬ (queryOut p cache sigH cont).hits Hout) :
    ∃ cache',
      p ∈ cache'.map Prod.fst ∧
      (∀ q ∈ cache.map Prod.fst, q ∈ cache'.map Prod.fst) ∧
      (p ∉ cache.map Prod.fst → Hout p ∉ sigH) ∧
      (∀ q ∈ cache'.map Prod.fst, q = p ∨ q ∈ cache.map Prod.fst) ∧
      CacheGood Hout cache' ∧
      ¬ (cont (Hout p) cache').hits Hout := by
  unfold queryOut at hnh
  cases hl : cache.lookup p with
  | some h =>
    rw [hl] at hnh
    obtain ⟨hp_mem, rfl⟩ := cache_lookup_eq_some hgood hl
    exact ⟨cache, hp_mem, fun _ hq => hq, fun hnot => absurd hp_mem hnot,
      fun _ hq => Or.inr hq, hgood, hnh⟩
  | none =>
    rw [hl] at hnh
    simp only [OutTree.hits, not_or, List.mem_append] at hnh
    obtain ⟨⟨hnotVal, hnotSig⟩, hnh_cont⟩ := hnh
    have hgood' : CacheGood Hout ((p, Hout p) :: cache) := by
      refine ⟨fun q h hmem => ?_, fun p₁ hp₁ p₂ hp₂ hne heq => ?_⟩
      · rcases List.mem_cons.mp hmem with hcons | hmem'
        · simp only [Prod.mk.injEq] at hcons
          rw [hcons.1, hcons.2]
        · exact hgood.1 q h hmem'
      · simp only [List.map_cons, List.mem_cons] at hp₁ hp₂
        rcases hp₁ with hp₁_eq | hp₁ <;> rcases hp₂ with hp₂_eq | hp₂
        · exact hne (hp₁_eq.trans hp₂_eq.symm)
        · rw [hp₁_eq] at heq
          rw [List.mem_map] at hp₂
          obtain ⟨⟨q, h⟩, hmem, hqp⟩ := hp₂
          dsimp only at hqp
          have hval : Hout p ∈ cache.map Prod.snd :=
            List.mem_map.mpr ⟨(q, h), hmem, by dsimp only; rw [← hgood.1 q h hmem, hqp, ← heq]⟩
          exact hnotVal hval
        · rw [hp₂_eq] at heq
          rw [List.mem_map] at hp₁
          obtain ⟨⟨q, h⟩, hmem, hqp⟩ := hp₁
          dsimp only at hqp
          have hval : Hout p ∈ cache.map Prod.snd :=
            List.mem_map.mpr ⟨(q, h), hmem, by dsimp only; rw [← hgood.1 q h hmem, hqp, heq]⟩
          exact hnotVal hval
        · exact hgood.2 p₁ hp₁ p₂ hp₂ hne heq
    refine ⟨(p, Hout p) :: cache, List.mem_cons_self, fun q hq => List.mem_cons_of_mem p hq,
      fun _ => hnotSig, fun q hq => by simpa [List.map_cons] using hq, hgood', hnh_cont⟩

private theorem queryOutList_not_hits [DecidableEq OutPreimage]
    (Hout : OutPreimage → HashOut)
    (ps : List OutPreimage) (cache : List (OutPreimage × HashOut)) (sigH : List HashOut)
    (hgood : CacheGood Hout cache)
    (hnh : ¬ (queryOutList ps cache sigH).hits Hout) :
    ∃ cache',
      (∀ p ∈ ps, p ∈ cache'.map Prod.fst) ∧
      (∀ q ∈ cache.map Prod.fst, q ∈ cache'.map Prod.fst) ∧
      (∀ q ∈ cache'.map Prod.fst, q ∉ cache.map Prod.fst → Hout q ∉ sigH) ∧
      CacheGood Hout cache' := by
  induction ps generalizing cache with
  | nil =>
    exact ⟨cache, fun _ h => by simp at h, fun _ h => h, fun _ h1 h2 => absurd h1 h2, hgood⟩
  | cons p ps ih =>
    dsimp only [queryOutList] at hnh
    obtain ⟨cache₁, hp₁, hsub₁, hsig₁, hor₁, hgood₁, hnh₁⟩ :=
      queryOut_not_hits Hout p cache sigH _ hgood hnh
    obtain ⟨cache₂, hps₂, hsub₂, hsig₂, hgood₂⟩ := ih cache₁ hgood₁ hnh₁
    refine ⟨cache₂, fun q hq => ?_, fun q hq => hsub₂ q (hsub₁ q hq), fun q hq hnot => ?_, hgood₂⟩
    · rcases List.mem_cons.mp hq with hqp | hq'
      · rw [hqp]; exact hsub₂ p hp₁
      · exact hps₂ q hq'
    · by_cases hq₁ : q ∈ cache₁.map Prod.fst
      · rcases hor₁ q hq₁ with rfl | hq0
        · exact hsig₁ hnot
        · exact absurd hq0 hnot
      · exact hsig₂ q hq hq₁

private theorem buildPhase2Tree_not_hits {d : Nat} [DecidableEq OutPreimage]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (hencSig : Function.Injective enc.encodeSig)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut) (Hsig : SigPreimage → RawDigest)
    (freshRow : OutPreimage → L → Fin d → RawDigest)
    (U_list : List OutPreimage)
    (Hsig' : SigPreimage → RawDigest)
    (hHsig'_in : ∀ p ∈ U_list, ∀ (i : Fin d) (lt : L),
      Hsig' (enc.encodeSig (i, Hout p, lt)) = freshRow p lt i)
    (hHsig'_out : ∀ sp, (∀ p ∈ U_list, ∀ (i : Fin d) (lt : L),
      enc.encodeSig (i, Hout p, lt) ≠ sp) → Hsig' sp = Hsig sp)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L (M × (S × L) × G))
    (cache : List (OutPreimage × HashOut)) (sigH : List HashOut) (seen : List HashOut)
    (hgood : CacheGood Hout cache)
    (hseen_eq : ∀ h, h ∈ seen ↔ ∃ p ∈ cache.map Prod.fst, Hout p = h)
    (hnh : ¬ (buildPhase2Tree enc H HkdfSalt HkdfMask Hsig freshRow U_list st cache sigH).hits Hout) :
    let o' : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
      { H, HkdfSalt, HkdfMask, Hout, Hsig := Hsig' }
    let tr := st.trace o' seen
    ∃ cache',
      CacheGood Hout cache' ∧
      (∀ q ∈ cache.map Prod.fst, q ∈ cache'.map Prod.fst) ∧
      (∀ p ∈ U_list, p ∈ cache'.map Prod.fst) ∧
      (∀ p ∈ tr.2.2.1, p ∈ cache'.map Prod.fst) ∧
      enc.encodeOut (tr.1.1, tr.1.2.1.1) ∈ cache'.map Prod.fst ∧
      (∀ q ∈ cache'.map Prod.fst, q ∉ cache.map Prod.fst → Hout q ∉ sigH) ∧
      (∀ x ∈ tr.2.2.2.1, ∀ (i : Fin d) h lt',
        enc.encodeSig (i, h, lt') = x.1 → h ∉ x.2 → ∀ p' ∈ cache'.map Prod.fst, Hout p' ≠ h) := by
  induction st generalizing cache sigH seen with
  | done out =>
    dsimp only [buildPhase2Tree] at hnh
    obtain ⟨cache₁, hfin₁, hsub₁, hsig₁, hor₁, hgood₁, hnh₁⟩ :=
      queryOut_not_hits Hout (enc.encodeOut (out.1, out.2.1.1)) cache sigH _ hgood hnh
    obtain ⟨cache₂, hU₂, hsub₂, hsig₂, hgood₂⟩ :=
      queryOutList_not_hits Hout U_list cache₁ sigH hgood₁ hnh₁
    refine ⟨cache₂, hgood₂, fun q hq => hsub₂ q (hsub₁ q hq), hU₂,
      fun _ h => by simp [Layer2Strategy.trace] at h, hsub₂ _ hfin₁, ?_,
      fun _ h => by simp [Layer2Strategy.trace] at h⟩
    intro q hq hnot
    by_cases hq₁ : q ∈ cache₁.map Prod.fst
    · rcases hor₁ q hq₁ with rfl | hq0
      · exact hsig₁ hnot
      · exact absurd hq0 hnot
    · exact hsig₂ q hq hq₁
  | hash x next ih =>
    exact ih (H x) cache sigH seen hgood hseen_eq hnh
  | kdfSalt sd idx next ih =>
    exact ih (HkdfSalt (sd, idx)) cache sigH seen hgood hseen_eq hnh
  | kdfMask sd idx next ih =>
    exact ih (HkdfMask (sd, idx)) cache sigH seen hgood hseen_eq hnh
  | hashOut p next ih =>
    dsimp only [buildPhase2Tree] at hnh
    obtain ⟨cache₁, hp₁, hsub₁, hsig₁, hor₁, hgood₁, hnh₁⟩ :=
      queryOut_not_hits Hout p cache sigH _ hgood hnh
    have hseen₁ : ∀ h, h ∈ Hout p :: seen ↔ ∃ q ∈ cache₁.map Prod.fst, Hout q = h := by
      intro h
      rw [List.mem_cons, hseen_eq]
      constructor
      · rintro (rfl | ⟨q, hq, rfl⟩)
        · exact ⟨p, hp₁, rfl⟩
        · exact ⟨q, hsub₁ q hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        rcases hor₁ q hq with rfl | hq0
        · exact Or.inl rfl
        · exact Or.inr ⟨q, hq0, rfl⟩
    obtain ⟨cache₂, hgood₂, hsub₂, hU₂, hout₂, hfin₂, hsig₂, hpre₂⟩ :=
      ih (Hout p) cache₁ sigH (Hout p :: seen) hgood₁ hseen₁ hnh₁
    refine ⟨cache₂, hgood₂, fun q hq => hsub₂ q (hsub₁ q hq), hU₂, ?_, hfin₂, ?_, hpre₂⟩
    · intro q hq
      rcases List.mem_cons.mp hq with hqp | hq'
      · rw [hqp]; exact hsub₂ p hp₁
      · exact hout₂ q hq'
    · intro q hq hnot
      by_cases hq₁ : q ∈ cache₁.map Prod.fst
      · rcases hor₁ q hq₁ with rfl | hq0
        · exact hsig₁ hnot
        · exact absurd hq0 hnot
      · exact hsig₂ q hq hq₁
  | hashSig sp next ih =>
    classical
    dsimp only [buildPhase2Tree] at hnh
    let w :=
      if hq : ∃ (p : OutPreimage) (i : Fin d) (h : HashOut) (lt : L),
          p ∈ U_list ∧ cache.lookup p = some h ∧ enc.encodeSig (i, h, lt) = sp then
        freshRow hq.choose hq.choose_spec.choose_spec.choose_spec.choose hq.choose_spec.choose
      else Hsig sp
    obtain ⟨cache₂, hgood₂, hsub₂, hU₂, hout₂, hfin₂, hsig₂, hpre₂⟩ :=
      ih w cache (sigHashOf enc sp ++ sigH) seen hgood hseen_eq hnh
    have hw_eq : w = Hsig' sp := by
      dsimp only [w]
      split_ifs with hq
      · let p := hq.choose
        let i := hq.choose_spec.choose
        let h := hq.choose_spec.choose_spec.choose
        let lt := hq.choose_spec.choose_spec.choose_spec.choose
        obtain ⟨hpU, hlook, heq⟩ := hq.choose_spec.choose_spec.choose_spec.choose_spec
        obtain ⟨-, hhp⟩ := cache_lookup_eq_some hgood hlook
        have hsp : enc.encodeSig (i, Hout p, lt) = sp := by rw [hhp]; exact heq
        exact (hHsig'_in p hpU i lt).symm.trans (congrArg Hsig' hsp)
      · symm
        refine hHsig'_out sp fun p hpU i lt heq => ?_
        by_cases hp_in : p ∈ cache.map Prod.fst
        · exact hq ⟨p, i, Hout p, lt, hpU, cache_lookup_some_of_mem hgood hp_in, heq⟩
        · have hp_in₂ := hU₂ p hpU
          have hnot_sig := hsig₂ p hp_in₂ hp_in
          have hmem_sig : Hout p ∈ sigHashOf enc sp ++ sigH :=
            List.mem_append_left sigH (mem_sigHashOf_of_encodeSig enc hencSig i (Hout p) lt sp heq)
          exact hnot_sig hmem_sig
    dsimp only [Layer2Strategy.trace]
    rw [← hw_eq]
    refine ⟨cache₂, hgood₂, hsub₂, hU₂, hout₂, hfin₂, ?_, ?_⟩
    · intro q hq hnot hmem
      exact hsig₂ q hq hnot (List.mem_append_right _ hmem)
    · intro x hx i h lt' heq hnotseen p' hp' hpeq
      rcases List.mem_cons.mp hx with rfl | hx'
      · by_cases hp_in : p' ∈ cache.map Prod.fst
        · exact hnotseen ((hseen_eq h).mpr ⟨p', hp_in, hpeq⟩)
        · have hnot_sig := hsig₂ p' hp' hp_in
          have hmem_sig : Hout p' ∈ sigHashOf enc sp ++ sigH :=
            List.mem_append_left sigH
              (mem_sigHashOf_of_encodeSig enc hencSig i (Hout p') lt' sp (by rw [hpeq]; exact heq))
          exact hnot_sig hmem_sig
      · exact hpre₂ x hx' i h lt' heq hnotseen p' hp' hpeq

private theorem buildPhase1Tree_not_hits {d : Nat} [DecidableEq OutPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (hencSig : Function.Injective enc.encodeSig)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : OutPreimage → HashOut) (Hsig : SigPreimage → RawDigest)
    (freshRow : OutPreimage → L → Fin d → RawDigest)
    (k : K) (seed : Seed)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (hnh : ¬ (buildPhase1Tree enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed a [] []).hits Hout) :
    let x' := swapHsig enc spec embedIdx H HkdfSalt HkdfMask Hout seed a (Hsig, freshRow)
    let o' : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
      { H, HkdfSalt, HkdfMask, Hout, Hsig := x'.1 }
    let tr := genTranscript enc red spec embedIdx o' k seed a
    ¬ badHashTranscript enc Hout tr.2.1 tr.2.2 := by
  classical
  let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
    { H, HkdfSalt, HkdfMask, Hout, Hsig }
  have hgen :
      ∀ (st : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
        (cache : List (OutPreimage × HashOut)) (sigH : List HashOut) (seen : List HashOut),
        CacheGood Hout cache →
        (∀ h, h ∈ seen ↔ ∃ p ∈ cache.map Prod.fst, Hout p = h) →
        ¬ (buildPhase1Tree enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed st cache sigH).hits Hout →
        let tr1 := st.trace o seen
        match tr1.1 with
        | .output m ρ _ =>
          ∃ cache',
            CacheGood Hout cache' ∧
            (∀ q ∈ cache.map Prod.fst, q ∈ cache'.map Prod.fst) ∧
            (∀ p ∈ tr1.2.2.1, p ∈ cache'.map Prod.fst) ∧
            enc.encodeOut (m, ρ.1) ∈ cache'.map Prod.fst ∧
            (∀ q ∈ cache'.map Prod.fst, q ∉ cache.map Prod.fst → Hout q ∉ sigH) ∧
            (∀ x ∈ tr1.2.2.2.1, ∀ (i : Fin d) h lt',
              enc.encodeSig (i, h, lt') = x.1 → h ∉ x.2 → ∀ p' ∈ cache'.map Prod.fst, Hout p' ≠ h)
        | .request m next =>
          let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
          let μs : Fin E → L := fun e => HkdfMask (seed, embedIdx e)
          let honestP : Fin E → OutPreimage := fun e => enc.encodeOut (m, spec.saltOf ss e)
          let out1All := cache.map Prod.fst ++ tr1.2.2.1
          let U : Set OutPreimage := {p | (∃ e : Fin E, honestP e = p) ∧ p ∉ out1All}
          let Hsig' : SigPreimage → RawDigest := fun sp =>
            if h : ∃ p ∈ U, ∃ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) = sp then
              freshRow h.choose h.choose_spec.2.choose_spec.choose h.choose_spec.2.choose
            else Hsig sp
          let o' : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
            { H, HkdfSalt, HkdfMask, Hout, Hsig := Hsig' }
          let rep := spec.sign H (layer2Chal enc red Hout Hsig') k m ss μs
          let tr2 := (next rep).trace o' tr1.2.2.2.2
          ∃ cache',
            CacheGood Hout cache' ∧
            (∀ q ∈ cache.map Prod.fst, q ∈ cache'.map Prod.fst) ∧
            (∀ p ∈ tr1.2.2.1, p ∈ cache'.map Prod.fst) ∧
            (∀ e : Fin E, honestP e ∈ cache'.map Prod.fst) ∧
            (∀ p ∈ tr2.2.2.1, p ∈ cache'.map Prod.fst) ∧
            enc.encodeOut (tr2.1.1, tr2.1.2.1.1) ∈ cache'.map Prod.fst ∧
            (∀ q ∈ cache'.map Prod.fst, q ∉ cache.map Prod.fst → Hout q ∉ sigH) ∧
            (∀ x ∈ tr1.2.2.2.1 ++ tr2.2.2.2.1, ∀ (i : Fin d) h lt',
              enc.encodeSig (i, h, lt') = x.1 → h ∉ x.2 → ∀ p' ∈ cache'.map Prod.fst, Hout p' ≠ h) ∧
            (∀ p ∈ U, Hout p ∉ tr1.2.2.2.2) := by
    intro st
    induction st with
    | done mv =>
      intro cache sigH seen hgood hseen hnh'
      cases mv with
      | output m ρ g =>
        dsimp only [buildPhase1Tree] at hnh'
        obtain ⟨cache₁, hfin₁, hsub₁, hsig₁, hor₁, hgood₁, -⟩ :=
          queryOut_not_hits Hout (enc.encodeOut (m, ρ.1)) cache sigH _ hgood hnh'
        refine ⟨cache₁, hgood₁, hsub₁, fun _ h => by simp [Layer2Strategy.trace] at h, hfin₁, ?_,
          fun _ h => by simp [Layer2Strategy.trace] at h⟩
        intro q hq hnot
        rcases hor₁ q hq with rfl | hq0
        · exact hsig₁ hnot
        · exact absurd hq0 hnot
      | request m next =>
        dsimp only [buildPhase1Tree] at hnh'
        let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
        let μs : Fin E → L := fun e => HkdfMask (seed, embedIdx e)
        let honestP : Fin E → OutPreimage := fun e => enc.encodeOut (m, spec.saltOf ss e)
        let U_list := (List.ofFn honestP).filter (fun p => p ∉ cache.map Prod.fst)
        let U : Set OutPreimage := {p | (∃ e : Fin E, honestP e = p) ∧ p ∉ cache.map Prod.fst ++ []}
        have hU_iff : ∀ p, p ∈ U_list ↔ p ∈ U := by
          intro p
          simp [U_list, U, List.mem_filter, List.mem_ofFn]
        let Hsig' : SigPreimage → RawDigest := fun sp =>
          if h : ∃ p ∈ U, ∃ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) = sp then
            freshRow h.choose h.choose_spec.2.choose_spec.choose h.choose_spec.2.choose
          else Hsig sp
        have hcov : ∀ (st₂ : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L (M × (S × L) × G))
            (c₂ : List (OutPreimage × HashOut)) (s₂ : List HashOut),
            CacheGood Hout c₂ →
            ¬ (buildPhase2Tree enc H HkdfSalt HkdfMask Hsig freshRow U_list st₂ c₂ s₂).hits Hout →
            ∃ c₃, CacheGood Hout c₃ ∧ (∀ q ∈ c₂.map Prod.fst, q ∈ c₃.map Prod.fst) ∧
              ∀ p ∈ U_list, p ∈ c₃.map Prod.fst := by
          intro st₂
          induction st₂ with
          | done out =>
            intro c₂ s₂ hg₂ hnh₂
            obtain ⟨c₃, -, hsub₃, -, -, hg₃, hnh₃⟩ := queryOut_not_hits Hout _ c₂ s₂ _ hg₂ hnh₂
            obtain ⟨c₄, hU₄, hsub₄, -, hg₄⟩ := queryOutList_not_hits Hout U_list c₃ s₂ hg₃ hnh₃
            exact ⟨c₄, hg₄, fun q hq => hsub₄ q (hsub₃ q hq), hU₄⟩
          | hash x nx ih₂ => intro c₂ s₂ hg₂ hnh₂; exact ih₂ (H x) c₂ s₂ hg₂ hnh₂
          | kdfSalt sd idx nx ih₂ => intro c₂ s₂ hg₂ hnh₂; exact ih₂ _ c₂ s₂ hg₂ hnh₂
          | kdfMask sd idx nx ih₂ => intro c₂ s₂ hg₂ hnh₂; exact ih₂ _ c₂ s₂ hg₂ hnh₂
          | hashOut q nx ih₂ =>
            intro c₂ s₂ hg₂ hnh₂
            obtain ⟨c₃, -, hsub₃, -, -, hg₃, hnh₃⟩ := queryOut_not_hits Hout q c₂ s₂ _ hg₂ hnh₂
            obtain ⟨c₄, hg₄, hsub₄, hU₄⟩ := ih₂ (Hout q) c₃ s₂ hg₃ hnh₃
            exact ⟨c₄, hg₄, fun r hr => hsub₄ r (hsub₃ r hr), hU₄⟩
          | hashSig sp nx ih₂ => intro c₂ s₂ hg₂ hnh₂; exact ih₂ _ c₂ _ hg₂ hnh₂
        obtain ⟨c₃, hg₃, hsub₃, hU₃⟩ := hcov _ cache sigH hgood hnh'
        have hHoutInjU : ∀ p₁ ∈ U, ∀ p₂ ∈ U, p₁ ≠ p₂ → Hout p₁ ≠ Hout p₂ := fun p₁ hp₁ p₂ hp₂ hne =>
          hg₃.2 p₁ (hU₃ p₁ ((hU_iff p₁).mpr hp₁)) p₂ (hU₃ p₂ ((hU_iff p₂).mpr hp₂)) hne
        have hHsig'_in : ∀ p ∈ U_list, ∀ (i : Fin d) (lt : L),
            Hsig' (enc.encodeSig (i, Hout p, lt)) = freshRow p lt i := by
          intro p hp i lt
          have hpU : p ∈ U := (hU_iff p).mp hp
          have hex : ∃ p' ∈ U, ∃ (i' : Fin d) (lt' : L),
              enc.encodeSig (i', Hout p', lt') = enc.encodeSig (i, Hout p, lt) :=
            ⟨p, hpU, i, lt, rfl⟩
          dsimp only [Hsig']
          simp only [hex, ↓reduceDIte]
          have hs := hencSig hex.choose_spec.2.choose_spec.choose_spec
          simp only [Prod.mk.injEq] at hs
          have hp_eq : hex.choose = p := by
            by_contra hne
            exact hHoutInjU hex.choose hex.choose_spec.1 p hpU hne hs.2.1
          exact congrArg (fun x : OutPreimage × L × Fin d => freshRow x.1 x.2.1 x.2.2)
            (show (hex.choose, hex.choose_spec.2.choose_spec.choose, hex.choose_spec.2.choose) =
                (p, lt, i) from Prod.ext hp_eq (Prod.ext hs.2.2 hs.1))
        have hHsig'_out : ∀ sp, (∀ p ∈ U_list, ∀ (i : Fin d) (lt : L),
            enc.encodeSig (i, Hout p, lt) ≠ sp) → Hsig' sp = Hsig sp := by
          intro sp hne
          dsimp only [Hsig']
          have hnot : ¬ ∃ p ∈ U, ∃ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) = sp := by
            rintro ⟨p, hpU, i, lt, heq⟩
            exact hne p ((hU_iff p).mpr hpU) i lt heq
          simp only [hnot, ↓reduceDIte]
        let chalIdeal : M × (S × L) → (Fin d → Scalar) := fun l i =>
          let p := enc.encodeOut (l.1, l.2.1)
          red.reduce (match cache.lookup p with
            | some h => Hsig (enc.encodeSig (i, h, l.2.2))
            | none => freshRow p l.2.2 i)
        have hrep_eq :
            spec.sign H chalIdeal k m ss μs = spec.sign H (layer2Chal enc red Hout Hsig') k m ss μs := by
          refine spec.congr H chalIdeal (layer2Chal enc red Hout Hsig') k m ss μs fun e lt => ?_
          funext i
          dsimp only [chalIdeal, layer2Chal]
          congr 1
          cases hl : cache.lookup (honestP e) with
          | some h =>
            obtain ⟨hp_in, hh⟩ := cache_lookup_eq_some hgood hl
            rw [← hh]
            symm
            refine hHsig'_out _ fun p hpU i' lt' heq => ?_
            have hs := hencSig heq
            simp only [Prod.mk.injEq] at hs
            have hp_not_in : p ∉ cache.map Prod.fst := by
              have h2 := ((hU_iff p).mp hpU).2
              simpa using h2
            have hne : p ≠ honestP e := fun h => hp_not_in (h ▸ hp_in)
            exact hg₃.2 p (hU₃ p hpU) (honestP e) (hsub₃ _ hp_in) hne hs.2.1
          | none =>
            have hp_not_in := cache_lookup_none_not_mem hl
            have hpU : honestP e ∈ U_list := (hU_iff (honestP e)).mpr ⟨⟨e, rfl⟩, by simpa using hp_not_in⟩
            exact (hHsig'_in (honestP e) hpU i lt).symm
        rw [hrep_eq] at hnh'
        obtain ⟨cache', hgood', hsub', hU', hout2', hfin', hsig', hpre2'⟩ :=
          buildPhase2Tree_not_hits enc hencSig H HkdfSalt HkdfMask Hout Hsig freshRow U_list
            Hsig' hHsig'_in hHsig'_out _ cache sigH seen hgood hseen hnh'
        refine ⟨cache', hgood', hsub', fun _ h => by simp [Layer2Strategy.trace] at h, ?_,
          hout2', hfin', hsig', fun x hx => by
            simp only [Layer2Strategy.trace, List.nil_append] at hx
            exact hpre2' x hx, ?_⟩
        · intro e
          by_cases hmem : honestP e ∈ cache.map Prod.fst
          · exact hsub' _ hmem
          · exact hU' (honestP e) ((hU_iff (honestP e)).mpr ⟨⟨e, rfl⟩, by simpa using hmem⟩)
        · intro p hpU hseen_p
          obtain ⟨q, hq, hhq⟩ := (hseen (Hout p)).mp hseen_p
          have hp_not_in : p ∉ cache.map Prod.fst := by
            have h2 := hpU.2
            simpa [Layer2Strategy.trace] using h2
          have hne : p ≠ q := fun h => hp_not_in (h ▸ hq)
          exact hgood'.2 p (hU' p ((hU_iff p).mpr ⟨hpU.1, by simpa using hp_not_in⟩)) q (hsub' q hq) hne hhq.symm
    | hash x next ih =>
      intro cache sigH seen hgood hseen hnh'
      exact ih (H x) cache sigH seen hgood hseen hnh'
    | kdfSalt sd idx next ih =>
      intro cache sigH seen hgood hseen hnh'
      exact ih (HkdfSalt (sd, idx)) cache sigH seen hgood hseen hnh'
    | kdfMask sd idx next ih =>
      intro cache sigH seen hgood hseen hnh'
      exact ih (HkdfMask (sd, idx)) cache sigH seen hgood hseen hnh'
    | hashOut p next ih =>
      intro cache sigH seen hgood hseen hnh'
      dsimp only [buildPhase1Tree] at hnh'
      obtain ⟨cache₁, hp₁, hsub₁, hsig₁, hor₁, hgood₁, hnh₁⟩ :=
        queryOut_not_hits Hout p cache sigH _ hgood hnh'
      have hseen₁ : ∀ h, h ∈ Hout p :: seen ↔ ∃ q ∈ cache₁.map Prod.fst, Hout q = h := by
        intro h
        rw [List.mem_cons, hseen]
        constructor
        · rintro (rfl | ⟨q, hq, rfl⟩)
          · exact ⟨p, hp₁, rfl⟩
          · exact ⟨q, hsub₁ q hq, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          rcases hor₁ q hq with rfl | hq0
          · exact Or.inl rfl
          · exact Or.inr ⟨q, hq0, rfl⟩
      have hih := ih (Hout p) cache₁ sigH (Hout p :: seen) hgood₁ hseen₁ hnh₁
      have hset_eq : ∀ q, q ∈ cache₁.map Prod.fst ++ ((next (Hout p)).trace o (Hout p :: seen)).2.2.1 ↔
          q ∈ cache.map Prod.fst ++ p :: ((next (Hout p)).trace o (Hout p :: seen)).2.2.1 := by
        intro q
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (hq₁ | hq₂)
          · rcases hor₁ q hq₁ with rfl | hq0
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl hq0
          · exact Or.inr (Or.inr hq₂)
        · rintro (hq0 | rfl | hq₂)
          · exact Or.inl (hsub₁ q hq0)
          · exact Or.inl hp₁
          · exact Or.inr hq₂
      dsimp only [Layer2Strategy.trace]
      dsimp only at hih
      cases hmv : ((next (Hout p)).trace o (Hout p :: seen)).1 with
      | output m ρ g =>
        rw [hmv] at hih
        obtain ⟨cache', hgood', hsub', hout', hfin', hsig', hpre'⟩ := hih
        refine ⟨cache', hgood', fun q hq => hsub' q (hsub₁ q hq), ?_, hfin', ?_, hpre'⟩
        · intro q hq
          rcases List.mem_cons.mp hq with hqp | hq'
          · rw [hqp]; exact hsub' p hp₁
          · exact hout' q hq'
        · intro q hq hnot
          by_cases hq₁ : q ∈ cache₁.map Prod.fst
          · rcases hor₁ q hq₁ with rfl | hq0
            · exact hsig₁ hnot
            · exact absurd hq0 hnot
          · exact hsig' q hq hq₁
      | request m next₂ =>
        rw [hmv] at hih
        dsimp only at hih
        have hU_eq : ({q | (∃ e : Fin E, enc.encodeOut (m, spec.saltOf (fun e => HkdfSalt (seed, embedIdx e)) e) = q) ∧
            q ∉ cache₁.map Prod.fst ++ ((next (Hout p)).trace o (Hout p :: seen)).2.2.1} : Set OutPreimage) =
          {q | (∃ e : Fin E, enc.encodeOut (m, spec.saltOf (fun e => HkdfSalt (seed, embedIdx e)) e) = q) ∧
            q ∉ cache.map Prod.fst ++ p :: ((next (Hout p)).trace o (Hout p :: seen)).2.2.1} := by
          ext q
          simp only [Set.mem_ofPred_eq, hset_eq]
        rw [hU_eq] at hih
        obtain ⟨cache', hgood', hsub', hout1', hhon', hout2', hfin', hsig', hpre', hU_not_seen⟩ := hih
        refine ⟨cache', hgood', fun q hq => hsub' q (hsub₁ q hq), ?_, hhon', hout2', hfin', ?_, hpre', hU_not_seen⟩
        · intro q hq
          rcases List.mem_cons.mp hq with hqp | hq'
          · rw [hqp]; exact hsub' p hp₁
          · exact hout1' q hq'
        · intro q hq hnot
          by_cases hq₁ : q ∈ cache₁.map Prod.fst
          · rcases hor₁ q hq₁ with rfl | hq0
            · exact hsig₁ hnot
            · exact absurd hq0 hnot
          · exact hsig' q hq hq₁
    | hashSig sp next ih =>
      intro cache sigH seen hgood hseen hnh'
      dsimp only [buildPhase1Tree] at hnh'
      have hih := ih (Hsig sp) cache (sigHashOf enc sp ++ sigH) seen hgood hseen hnh'
      dsimp only [Layer2Strategy.trace]
      dsimp only at hih
      cases hmv : ((next (Hsig sp)).trace o seen).1 with
      | output m ρ g =>
        rw [hmv] at hih
        obtain ⟨cache', hgood', hsub', hout', hfin', hsig', hpre'⟩ := hih
        refine ⟨cache', hgood', hsub', hout', hfin',
          fun q hq hnot hm => hsig' q hq hnot (List.mem_append_right _ hm), ?_⟩
        intro x hx i h lt' heq hnotseen p' hp' hpeq
        rcases List.mem_cons.mp hx with rfl | hx'
        · by_cases hp_in : p' ∈ cache.map Prod.fst
          · exact hnotseen ((hseen h).mpr ⟨p', hp_in, hpeq⟩)
          · exact hsig' p' hp' hp_in
              (List.mem_append_left sigH
                (mem_sigHashOf_of_encodeSig enc hencSig i (Hout p') lt' sp (by rw [hpeq]; exact heq)))
        · exact hpre' x hx' i h lt' heq hnotseen p' hp' hpeq
      | request m next₂ =>
        rw [hmv] at hih
        obtain ⟨cache', hgood', hsub', hout1', hhon', hout2', hfin', hsig', hpre', hU_not_seen⟩ := hih
        refine ⟨cache', hgood', hsub', hout1', hhon', hout2', hfin',
          fun q hq hnot hm => hsig' q hq hnot (List.mem_append_right _ hm), ?_, hU_not_seen⟩
        intro x hx i h lt' heq hnotseen p' hp' hpeq
        rw [List.cons_append] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · by_cases hp_in : p' ∈ cache.map Prod.fst
          · exact hnotseen ((hseen h).mpr ⟨p', hp_in, hpeq⟩)
          · exact hsig' p' hp' hp_in
              (List.mem_append_left sigH
                (mem_sigHashOf_of_encodeSig enc hencSig i (Hout p') lt' sp (by rw [hpeq]; exact heq)))
        · exact hpre' x hx' i h lt' heq hnotseen p' hp' hpeq
  have h0 := hgen a [] [] [] ⟨fun _ _ h => by simp at h, fun _ h => by simp at h⟩
    (fun _ => by simp) hnh
  dsimp only at h0
  rcases htr : a.trace o [] with ⟨mv, kdf1, out1, sig1, seen1⟩
  rw [htr] at h0
  cases mv with
  | output m ρ g =>
    obtain ⟨cache', hgood', -, hout', hfin', -, hpre'⟩ := h0
    have hsw : swapHsig enc spec embedIdx H HkdfSalt HkdfMask Hout seed a (Hsig, freshRow) =
        (Hsig, freshRow) := by
      dsimp only [swapHsig]
      rw [htr]
    dsimp only
    rw [hsw]
    rintro (⟨p₁, hp₁, p₂, hp₂, hne, heq⟩ | ⟨x, hx, i, h, lt', heq, hnotseen, p', hp', hpeq⟩)
    · have hsub : ∀ p ∈ (genTranscript enc red spec embedIdx o k seed a).2.1, p ∈ cache'.map Prod.fst := by
        intro p hp
        simp only [genTranscript, htr] at hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hout' p h1
        · simp only [List.mem_singleton] at h2
          rw [h2]; exact hfin'
      exact hgood'.2 p₁ (hsub p₁ hp₁) p₂ (hsub p₂ hp₂) hne heq
    · have hsub : ∀ p ∈ (genTranscript enc red spec embedIdx o k seed a).2.1, p ∈ cache'.map Prod.fst := by
        intro p hp
        simp only [genTranscript, htr] at hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hout' p h1
        · simp only [List.mem_singleton] at h2
          rw [h2]; exact hfin'
      dsimp only [genTranscript] at hx
      rw [htr] at hx
      dsimp only at hx
      exact hpre' x hx i h lt' heq hnotseen p' (hsub p' hp') hpeq
  | request m next =>
    simp only [List.map_nil, List.nil_append] at h0
    obtain ⟨cache', hgood', -, hout1', hhon', hout2', hfin', -, hpre', hU_not_seen⟩ := h0
    let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
    let honestP : Fin E → OutPreimage := fun e => enc.encodeOut (m, spec.saltOf ss e)
    let U : Set OutPreimage := {p | (∃ e : Fin E, honestP e = p) ∧ p ∉ out1}
    have hU_in_cache' : ∀ p ∈ U, p ∈ cache'.map Prod.fst := by
      rintro p ⟨⟨e, rfl⟩, -⟩
      exact hhon' e
    have hCanSwap :
        (∀ p₁ ∈ U, ∀ p₂ ∈ U, p₁ ≠ p₂ → Hout p₁ ≠ Hout p₂) ∧
        (∀ p ∈ U, Hout p ∉ seen1) ∧
        (∀ p ∈ U, ∀ y ∈ sig1, ∀ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) ≠ y.1) := by
      refine ⟨fun p₁ h1 p₂ h2 hne => hgood'.2 p₁ (hU_in_cache' p₁ h1) p₂ (hU_in_cache' p₂ h2) hne,
        hU_not_seen, fun p hp y hy i lt heq => ?_⟩
      have hy_sub : ∀ h ∈ y.2, h ∈ seen1 := by
        have hmono : ∀ {β : Type} (s : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L β)
            (sn : List HashOut),
            (∀ h ∈ sn, h ∈ (s.trace o sn).2.2.2.2) ∧
            (∀ z ∈ (s.trace o sn).2.2.2.1, ∀ h ∈ z.2, h ∈ (s.trace o sn).2.2.2.2) := by
          intro β s
          induction s with
          | done _ => intro sn; exact ⟨fun _ h => h, fun _ h => by simp [Layer2Strategy.trace] at h⟩
          | hash x nx ih => intro sn; exact ih (o.H x) sn
          | kdfSalt sd idx nx ih => intro sn; exact ih (o.HkdfSalt (sd, idx)) sn
          | kdfMask sd idx nx ih => intro sn; exact ih (o.HkdfMask (sd, idx)) sn
          | hashOut q nx ih =>
            intro sn
            obtain ⟨h1, h2⟩ := ih (o.Hout q) (o.Hout q :: sn)
            exact ⟨fun h hh => h1 h (List.mem_cons_of_mem _ hh), h2⟩
          | hashSig sp nx ih =>
            intro sn
            obtain ⟨h1, h2⟩ := ih (o.Hsig sp) sn
            refine ⟨h1, fun z hz h hh => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact h1 h hh
            · exact h2 z hz' h hh
        have h := (hmono a []).2
        rw [htr] at h
        exact h y hy
      have hnot_y2 : Hout p ∉ y.2 := fun h => hU_not_seen p hp (hy_sub (Hout p) h)
      exact hpre' y (List.mem_append_left _ hy) i (Hout p) lt heq hnot_y2 p (hU_in_cache' p hp) rfl
    let Hsig' : SigPreimage → RawDigest := fun sp =>
      if h : ∃ p ∈ U, ∃ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) = sp then
        freshRow h.choose h.choose_spec.2.choose_spec.choose h.choose_spec.2.choose
      else Hsig sp
    have hsw_fst : (swapHsig enc spec embedIdx H HkdfSalt HkdfMask Hout seed a (Hsig, freshRow)).1 = Hsig' := by
      dsimp only [swapHsig]
      rw [htr]
      exact congrArg Prod.fst (ite_eq_left hCanSwap)
    let o' : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
      { H, HkdfSalt, HkdfMask, Hout, Hsig := Hsig' }
    have htr1_eq : a.trace o [] = a.trace o' [] := by
      refine trace_congr_sig o o' rfl rfl rfl rfl [] a fun y hy => ?_
      rw [htr] at hy
      dsimp only [o, o', Hsig']
      have hnot : ¬ ∃ p ∈ U, ∃ (i : Fin d) (lt : L), enc.encodeSig (i, Hout p, lt) = y.1 := by
        rintro ⟨p, hp, i, lt, heq⟩
        exact hCanSwap.2.2 p hp y hy i lt heq
      simp [hnot]
    dsimp only
    rw [hsw_fst]
    have hsub_all : ∀ p ∈ (genTranscript enc red spec embedIdx o' k seed a).2.1, p ∈ cache'.map Prod.fst := by
      intro p hp
      simp only [genTranscript, ← htr1_eq, htr] at hp
      rcases List.mem_append.mp hp with hp123 | hp4
      · rcases List.mem_append.mp hp123 with hp12 | hp3
        · rcases List.mem_append.mp hp12 with hp1 | hp2
          · exact hout1' p hp1
          · rw [List.mem_ofFn] at hp2
            obtain ⟨e, rfl⟩ := hp2
            exact hhon' e
        · exact hout2' p hp3
      · simp only [List.mem_singleton] at hp4
        rw [hp4]
        exact hfin'
    rintro (⟨p₁, hp₁, p₂, hp₂, hne, heq⟩ | ⟨x, hx, i, h, lt', heq, hnotseen, p', hp', hpeq⟩)
    · exact hgood'.2 p₁ (hsub_all p₁ hp₁) p₂ (hsub_all p₂ hp₂) hne heq
    · dsimp only [genTranscript] at hx
      rw [← htr1_eq, htr] at hx
      dsimp only at hx
      exact hpre' x hx i h lt' heq hnotseen p' (hsub_all p' hp') hpeq

/-- Pointwise fixed-`(H, k, a)` hash-transcript bad-event bound:
    `≤ (choose(nOut, 2) + qSig * nOut) / |HashOut|` with `nOut = qOut + E + 1`. -/
theorem prBadHashTranscriptFixed_le {d : Nat}
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage]
    [Fintype HashOut] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    [Fintype L] [DecidableEq L]
    (_c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (hencSig : Function.Injective enc.encodeSig)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (H : X → V) (k : K)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (qOut qSig : Nat)
    (hOutOK : a.OutWithin Layer2Move.OutWithin qOut)
    (hSigOK : a.SigWithin Layer2Move.SigWithin qSig) :
    let nOut := qOut + E + 1
    Pr{let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                      (OutPreimage → HashOut) × (SigPreimage → RawDigest) × Seed)}[
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
      let tr := genTranscript enc red spec embedIdx o k rest.2.2.2.2 a
      badHashTranscript enc rest.2.2.1 tr.2.1 tr.2.2] ≤
      ((nOut.choose 2 + qSig * nOut : ℕ) : ℝ≥0∞) / Fintype.card HashOut := by
  classical
  dsimp only
  set nOut := qOut + E + 1
  let e : ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
           (OutPreimage → HashOut) × (SigPreimage → RawDigest) × Seed) ≃
          ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) × Seed) ×
          ((OutPreimage → HashOut) × (SigPreimage → RawDigest)) :=
    { toFun := fun x => ((x.1, x.2.1, x.2.2.2.2), (x.2.2.1, x.2.2.2.1))
      invFun := fun y => (y.1.1, y.1.2.1, y.2.1, y.2.2, y.1.2.2)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
  refine le_of_eq_of_le (SampleableType.prEvent_uniformSample_equiv e
    (fun y =>
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt := y.1.1, HkdfMask := y.1.2.1, Hout := y.2.1, Hsig := y.2.2 }
      let tr := genTranscript enc red spec embedIdx o k y.1.2.2 a
      badHashTranscript enc y.2.1 tr.2.1 tr.2.2)) ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  refine prEvent_bind_le' _ _ _ fun ⟨HkdfSalt, HkdfMask, seed⟩ _ => ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  have hswap :
      Pr{let Hout ← $ᵗ (OutPreimage → HashOut)
         let Hsig ← $ᵗ (SigPreimage → RawDigest)}[
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt, HkdfMask, Hout, Hsig }
        let tr := genTranscript enc red spec embedIdx o k seed a
        badHashTranscript enc Hout tr.2.1 tr.2.2] =
      Pr{let x ← $ᵗ ((SigPreimage → RawDigest) × (OutPreimage → L → Fin d → RawDigest))
         let Hout ← $ᵗ (OutPreimage → HashOut)}[
        let x' := swapHsig enc spec embedIdx H HkdfSalt HkdfMask Hout seed a x
        let o' : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt, HkdfMask, Hout, Hsig := x'.1 }
        let tr := genTranscript enc red spec embedIdx o' k seed a
        badHashTranscript enc Hout tr.2.1 tr.2.2] := by
    rw [pr_swap _ ($ᵗ (OutPreimage → HashOut))]
    refine prEvent_bind_congr' ($ᵗ (OutPreimage → HashOut)) _ _ fun Hout => ?_
    symm
    have hbij := (swapHsig_involutive enc hencSig spec embedIdx H HkdfSalt HkdfMask Hout seed a).bijective
    rw [SampleableType.prEvent_uniformSample_comp_of_bijective hbij
      (fun x' => let o' : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt, HkdfMask, Hout, Hsig := x'.1 }
        let tr := genTranscript enc red spec embedIdx o' k seed a
        badHashTranscript enc Hout tr.2.1 tr.2.2)]
    exact SampleableType.prEvent_uniformSample_fst
      (fun Hsig : SigPreimage → RawDigest =>
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt, HkdfMask, Hout, Hsig }
        let tr := genTranscript enc red spec embedIdx o k seed a
        badHashTranscript enc Hout tr.2.1 tr.2.2)
  rw [hswap]
  refine prEvent_bind_le' _ _ _ fun ⟨Hsig, freshRow⟩ _ => ?_
  let Q := buildPhase1Tree enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed a [] []
  have hmono :
      Pr{let Hout ← $ᵗ (OutPreimage → HashOut)}[
        let x' := swapHsig enc spec embedIdx H HkdfSalt HkdfMask Hout seed a (Hsig, freshRow)
        let o' : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt, HkdfMask, Hout, Hsig := x'.1 }
        let tr := genTranscript enc red spec embedIdx o' k seed a
        badHashTranscript enc Hout tr.2.1 tr.2.2] ≤
      Pr{let Hout ← $ᵗ (OutPreimage → HashOut)}[Q.hits Hout] := by
    refine prEvent_mono _ _ _ fun Hout hbad => ?_
    by_contra hnh
    exact buildPhase1Tree_not_hits enc red hencSig spec embedIdx H HkdfSalt HkdfMask Hout Hsig
      freshRow k seed a hnh hbad
  refine hmono.trans ?_
  have hfresh : Q.Fresh [] :=
    buildPhase1Tree_fresh enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed a [] []
  have hbd : Q.Bounded 0 nOut qSig :=
    buildPhase1Tree_bounded enc red spec embedIdx H HkdfSalt HkdfMask Hsig freshRow k seed a
      qOut qSig qSig hOutOK hSigOK [] [] (by simp)
  have hle := outTree_hits_le Q [] 0 nOut qSig hfresh hbd
  have hsum : (∑ j ∈ Finset.range nOut, (0 + j + qSig)) = nOut.choose 2 + qSig * nOut := by
    simp only [Nat.zero_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, Finset.sum_range_id, Nat.choose_two_right, mul_comm nOut qSig]
  rw [hsum] at hle
  exact hle

private theorem prBadHashTranscriptGen_le {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage]
    [Fintype HashOut] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    [Fintype L] [DecidableEq L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (hencSig : Function.Injective enc.encodeSig)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (budget : Layer2Budget)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (hb : Layer2BudgetOK adv budget) :
    let nOut := budget.qOut + E + 1
    Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
          (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
          (RawDigest := RawDigest) (S := S) (L := L)
       let k ← c.base.keygen o.H
       let a ← adv (c.base.pk k)
       let seed ← $ᵗ Seed}[
      let tr := genTranscript enc red spec embedIdx o k seed a
      badHashTranscript enc o.Hout tr.2.1 tr.2.2] ≤
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / Fintype.card HashOut := by
  dsimp only
  rw [pr_layer2_base_reorder c adv
    (fun o k a seed =>
      let tr := genTranscript enc red spec embedIdx o k seed a
      badHashTranscript enc o.Hout tr.2.1 tr.2.2)]
  refine prEvent_bind_le' _ _ _ fun H _ =>
    prEvent_bind_le' _ _ _ fun k _ =>
    prEvent_bind_le' _ _ _ fun a ha =>
    prBadHashTranscriptFixed_le c enc red hencSig spec embedIdx H k a budget.qOut budget.qSig
      (hb (c.base.pk k) a ha).2.2.1 (hb (c.base.pk k) a ha).2.2.2

/-- **Public pointwise fixed-`(H, k, a)` Layer-2 bridge (general oracle-dependent check)**
    supporting key-dependent encodings and checks that may depend on queried `Hsig` cells
    (used in `Sha256RO.lean` for P2SH 32-byte `SIGHASH_SINGLE` outputs). -/
theorem layer2_fixed_bound_full {d : Nat}
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage]
    [Fintype HashOut] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (hencOut : Function.Injective enc.encodeOut)
    (hencSig : Function.Injective enc.encodeSig)
    (checkSig : (Seed × KdfIdx → S) → (Seed × KdfIdx → L) →
      (OutPreimage → HashOut) → (SigPreimage → RawDigest) →
      Option ((S × L) × G) → P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (checkL1 : (Seed × KdfIdx → S) → (Seed × KdfIdx → L) →
      (OutPreimage → HashOut) → (SigPreimage → red.Fiber) → (SigPreimage → Scalar) →
      (M × (S × L) → (Fin d → Scalar)) → Option ((S × L) × G) →
      P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (rule : WinRule M (S × L) G)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (budget : Layer2Budget)
    (H : X → V) (k : K)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (hKdfOK : a.KdfWithin Layer2Move.KdfWithin budget.qKdf)
    (hOutOK : a.OutWithin Layer2Move.OutWithin budget.qOut)
    (hSigOK : a.SigWithin Layer2Move.SigWithin budget.qSig)
    (hcheckSig : ∀ (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
      (Hout : OutPreimage → HashOut) (seed : Seed) (Hsig₁ Hsig₂ : SigPreimage → RawDigest),
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt, HkdfMask, Hout, Hsig := Hsig₁ }
      match a.trace o [] with
      | ⟨.output m ρ g, _, _, sig1, _⟩ =>
        (∀ x ∈ sig1, Hsig₁ x.1 = Hsig₂ x.1) →
        checkSig HkdfSalt HkdfMask Hout Hsig₁ none (c.base.pk k) (m, ρ) (layer2Chal enc red Hout Hsig₁ (m, ρ)) g =
        checkSig HkdfSalt HkdfMask Hout Hsig₂ none (c.base.pk k) (m, ρ) (layer2Chal enc red Hout Hsig₁ (m, ρ)) g
      | ⟨.request m next, _, _, sig1, seen1⟩ =>
        let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
        let μs : Fin E → L := fun e => HkdfMask (seed, embedIdx e)
        let rep := spec.sign H (layer2Chal enc red Hout Hsig₁) k m ss μs
        let tr2 := (next rep).trace o seen1
        (∀ x ∈ sig1 ++ tr2.2.2.2.1, Hsig₁ x.1 = Hsig₂ x.1) →
        checkSig HkdfSalt HkdfMask Hout Hsig₁ rep (c.base.pk k) (tr2.1.1, tr2.1.2.1)
          (layer2Chal enc red Hout Hsig₁ (tr2.1.1, tr2.1.2.1)) tr2.1.2.2 =
        checkSig HkdfSalt HkdfMask Hout Hsig₂ rep (c.base.pk k) (tr2.1.1, tr2.1.2.1)
          (layer2Chal enc red Hout Hsig₁ (tr2.1.1, tr2.1.2.1)) tr2.1.2.2)
    (hcheckMatch : ∀ (HkdfSalt HkdfSalt₁ : Seed × KdfIdx → S)
      (HkdfMask HkdfMask₁ : Seed × KdfIdx → L)
      (Hout : OutPreimage → HashOut) (Hfib : SigPreimage → red.Fiber)
      (HsigS HsigS₁ : SigPreimage → Scalar)
      (chal : M × (S × L) → (Fin d → Scalar)) (seed : Seed),
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt, HkdfMask, Hout, Hsig := fun sp => red.lift (Hfib sp) (HsigS sp) }
      let tr := genTranscript enc red spec embedIdx o k seed a
      ¬ badHashTranscript enc Hout tr.2.1 tr.2.2 →
      ¬ badSeedHit seed tr.1 →
      (∀ sd ≠ seed, (∀ idx, HkdfSalt₁ (sd, idx) = HkdfSalt (sd, idx)) ∧
        (∀ idx, HkdfMask₁ (sd, idx) = HkdfMask (sd, idx))) →
      (∀ m' s' lt' (i : Fin d), enc.encodeOut (m', s') ∈ tr.2.1 →
        chal (m', (s', lt')) i = HsigS (enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt'))) →
      (∀ sp, (∀ m' s' lt' (i : Fin d), enc.encodeOut (m', s') ∈ tr.2.1 →
          enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt') ≠ sp) →
        HsigS₁ sp = HsigS sp) →
      match a.run o with
      | .output m ρ g =>
        checkSig HkdfSalt HkdfMask Hout o.Hsig none (c.base.pk k) (m, ρ) (chal (m, ρ)) g =
        checkL1 HkdfSalt₁ HkdfMask₁ Hout Hfib HsigS₁ chal none (c.base.pk k) (m, ρ) (chal (m, ρ)) g
      | .request m next =>
        let ss : Fin E → S := fun e => HkdfSalt (seed, embedIdx e)
        let μs : Fin E → L := fun e => HkdfMask (seed, embedIdx e)
        let rep := spec.sign H (layer2Chal enc red Hout o.Hsig) k m ss μs
        let out := (next rep).run o
        checkSig HkdfSalt HkdfMask Hout o.Hsig rep (c.base.pk k) (out.1, out.2.1)
          (chal (out.1, out.2.1)) out.2.2 =
        checkL1 HkdfSalt₁ HkdfMask₁ Hout Hfib HsigS₁ chal rep (c.base.pk k) (out.1, out.2.1)
          (chal (out.1, out.2.1)) out.2.2) :
    let nOut := budget.qOut + E + 1
    Pr{let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                      (OutPreimage → HashOut) × (SigPreimage → RawDigest) × Seed)}[
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
      let chal := layer2Chal enc red o.Hout o.Hsig
      match a.run o with
      | .output m ρ g => verifyWith c (checkSig o.HkdfSalt o.HkdfMask o.Hout o.Hsig none) o.H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let ss : Fin E → S := fun e => o.HkdfSalt (rest.2.2.2.2, embedIdx e)
        let μs : Fin E → L := fun e => o.HkdfMask (rest.2.2.2.2, embedIdx e)
        let rep := spec.sign o.H chal k m ss μs
        let out := (next rep).run o
        rule m rep out ∧ verifyWith c (checkSig o.HkdfSalt o.HkdfMask o.Hout o.Hsig rep) o.H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] ≤
    Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
       let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
       let Hout ← $ᵗ (OutPreimage → HashOut)
       let Hfib ← $ᵗ (SigPreimage → red.Fiber)
       let HsigS ← $ᵗ (SigPreimage → Scalar)
       let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
       let ss ← $ᵗ (Fin E → S)
       let μs ← $ᵗ (Fin E → L)}[
      let t := translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS a
      match t.run H chal with
      | .output m ρ g => verifyWith c (checkL1 HkdfSalt HkdfMask Hout Hfib HsigS chal none) H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let rep := spec.sign H chal k m ss μs
        let out := (next rep).run H chal
        rule m rep out ∧ verifyWith c (checkL1 HkdfSalt HkdfMask Hout Hfib HsigS chal rep) H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] +
    (budget.qKdf : ℝ≥0∞) / Fintype.card Seed +
    ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / Fintype.card HashOut +
    ((budget.qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias := by
  classical
  dsimp only
  let Ω₀ := (Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
    (OutPreimage → HashOut) × (SigPreimage → RawDigest) × Seed
  let mkO (rest : Ω₀) : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
    { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
  let l2Win (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
      (seed : Seed) : Prop :=
    let chal := layer2Chal enc red o.Hout o.Hsig
    match a.run o with
    | .output m ρ g => verifyWith c (checkSig o.HkdfSalt o.HkdfMask o.Hout o.Hsig none) o.H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let ss : Fin E → S := fun e => o.HkdfSalt (seed, embedIdx e)
      let μs : Fin E → L := fun e => o.HkdfMask (seed, embedIdx e)
      let rep := spec.sign o.H chal k m ss μs
      let out := (next rep).run o
      rule m rep out ∧ verifyWith c (checkSig o.HkdfSalt o.HkdfMask o.Hout o.Hsig rep) o.H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true
  let l2Bad (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
      (seed : Seed) : Prop :=
    let tr := genTranscript enc red spec embedIdx o k seed a
    badHashTranscript enc o.Hout tr.2.1 tr.2.2 ∨ badSeedHit seed tr.1
  have hsplit :
      Pr{let rest ← $ᵗ Ω₀}[l2Win (mkO rest) rest.2.2.2.2] ≤
      Pr{let rest ← $ᵗ Ω₀}[l2Win (mkO rest) rest.2.2.2.2 ∧ ¬ l2Bad (mkO rest) rest.2.2.2.2] +
      Pr{let rest ← $ᵗ Ω₀}[
        let tr := genTranscript enc red spec embedIdx (mkO rest) k rest.2.2.2.2 a
        badHashTranscript enc rest.2.2.1 tr.2.1 tr.2.2] +
      Pr{let rest ← $ᵗ Ω₀}[
        badSeedHit rest.2.2.2.2 (genTranscript enc red spec embedIdx (mkO rest) k rest.2.2.2.2 a).1] := by
    have h1 := prEvent_le_prEvent_add_prEvent_and_not ($ᵗ Ω₀)
      (fun rest => l2Win (mkO rest) rest.2.2.2.2) (fun rest => l2Bad (mkO rest) rest.2.2.2.2)
    have h2 := prEvent_or_le ($ᵗ Ω₀)
      (fun rest => let tr := genTranscript enc red spec embedIdx (mkO rest) k rest.2.2.2.2 a
                   badHashTranscript enc rest.2.2.1 tr.2.1 tr.2.2)
      (fun rest => badSeedHit rest.2.2.2.2
        (genTranscript enc red spec embedIdx (mkO rest) k rest.2.2.2.2 a).1)
    calc Pr{let rest ← $ᵗ Ω₀}[l2Win (mkO rest) rest.2.2.2.2]
        ≤ Pr{let rest ← $ᵗ Ω₀}[l2Bad (mkO rest) rest.2.2.2.2] +
          Pr{let rest ← $ᵗ Ω₀}[l2Win (mkO rest) rest.2.2.2.2 ∧ ¬ l2Bad (mkO rest) rest.2.2.2.2] := h1
      _ = Pr{let rest ← $ᵗ Ω₀}[l2Win (mkO rest) rest.2.2.2.2 ∧ ¬ l2Bad (mkO rest) rest.2.2.2.2] +
          Pr{let rest ← $ᵗ Ω₀}[l2Bad (mkO rest) rest.2.2.2.2] := add_comm _ _
      _ ≤ _ := by rw [add_assoc]; exact add_le_add le_rfl h2
  have hred :
      Pr{let rest ← $ᵗ Ω₀}[l2Win (mkO rest) rest.2.2.2.2 ∧ ¬ l2Bad (mkO rest) rest.2.2.2.2] ≤
      Pr{let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                        (OutPreimage → HashOut) × Seed ×
                        (SigPreimage → red.Fiber) × (SigPreimage → Scalar))}[
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1,
            Hsig := fun sp => red.lift (rest.2.2.2.2.1 sp) (rest.2.2.2.2.2 sp) }
        l2Win o rest.2.2.2.1 ∧ ¬ l2Bad o rest.2.2.2.1] +
      ((budget.qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias := by
    let ε : ℝ≥0∞ := ((budget.qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias
    let eRaw : Ω₀ ≃
        ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (OutPreimage → HashOut) × Seed) ×
        (SigPreimage → RawDigest) :=
      { toFun := fun x => ((x.1, x.2.1, x.2.2.1, x.2.2.2.2), x.2.2.2.1)
        invFun := fun y => (y.1.1, y.1.2.1, y.1.2.2.1, y.2, y.1.2.2.2)
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl }
    let eLift : ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                 (OutPreimage → HashOut) × Seed ×
                 (SigPreimage → red.Fiber) × (SigPreimage → Scalar)) ≃
                ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) × (OutPreimage → HashOut) × Seed) ×
                ((SigPreimage → red.Fiber) × (SigPreimage → Scalar)) :=
      { toFun := fun x => ((x.1, x.2.1, x.2.2.1, x.2.2.2.1), x.2.2.2.2)
        invFun := fun y => (y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2, y.2)
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
    have heqRaw := SampleableType.prEvent_uniformSample_equiv eRaw
      (fun y =>
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := y.1.1, HkdfMask := y.1.2.1, Hout := y.1.2.2.1, Hsig := y.2 }
        l2Win o y.1.2.2.2 ∧ ¬ l2Bad o y.1.2.2.2)
    have heqLift := SampleableType.prEvent_uniformSample_equiv eLift
      (fun y =>
        let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
          { H, HkdfSalt := y.1.1, HkdfMask := y.1.2.1, Hout := y.1.2.2.1,
            Hsig := fun sp => red.lift (y.2.1 sp) (y.2.2 sp) }
        l2Win o y.1.2.2.2 ∧ ¬ l2Bad o y.1.2.2.2)
    refine le_of_eq_of_le heqRaw (le_of_le_of_eq ?_ (congrArg (· + ε) heqLift.symm))
    rw [SampleableType.prEvent_uniformSample_prod, SampleableType.prEvent_uniformSample_prod]
    refine prEvent_bind_le_add _ _ _ ε fun ⟨HkdfSalt, HkdfMask, Hout, seed⟩ _ => ?_
    rw [SampleableType.prEvent_uniformSample_prod]
    exact scalar_reduction_hybrid c enc red (checkSig HkdfSalt HkdfMask Hout) rule spec embedIdx H HkdfSalt HkdfMask
      Hout k seed a budget.qSig hSigOK (hcheckSig HkdfSalt HkdfMask Hout seed)
  have hlift := layer2_sim_lifted_fixed c enc red hencOut hencSig checkSig checkL1 rule spec embedIdx H k a hcheckMatch
  have hseed := prSeedHitFixed_le c enc red spec embedIdx H k a budget.qKdf hKdfOK
  have hhash := prBadHashTranscriptFixed_le c enc red hencSig spec embedIdx H k a
    budget.qOut budget.qSig hOutOK hSigOK
  have hcomb := hred.trans (add_le_add hlift le_rfl)
  have htot := hsplit.trans (add_le_add (add_le_add hcomb hhash) hseed)
  set P₁ := Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
               let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
               let Hout ← $ᵗ (OutPreimage → HashOut)
               let Hfib ← $ᵗ (SigPreimage → red.Fiber)
               let HsigS ← $ᵗ (SigPreimage → Scalar)
               let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
               let ss ← $ᵗ (Fin E → S)
               let μs ← $ᵗ (Fin E → L)}[
              let t := translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS a
              match t.run H chal with
              | .output m ρ g => verifyWith c (checkL1 HkdfSalt HkdfMask Hout Hfib HsigS chal none) H chal (c.base.pk k) m ρ g = true
              | .request m next =>
                let rep := spec.sign H chal k m ss μs
                let out := (next rep).run H chal
                rule m rep out ∧ verifyWith c (checkL1 HkdfSalt HkdfMask Hout Hfib HsigS chal rep) H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true]
  set eB := ((budget.qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias
  set eH := (((budget.qOut + E + 1).choose 2 + budget.qSig * (budget.qOut + E + 1) : ℕ) : ℝ≥0∞) /
    Fintype.card HashOut
  set eS := (budget.qKdf : ℝ≥0∞) / Fintype.card Seed
  calc Pr{let rest ← $ᵗ Ω₀}[l2Win (mkO rest) rest.2.2.2.2]
      ≤ (P₁ + eB) + eH + eS := htot
    _ = P₁ + eS + eH + eB := by ac_rfl

/-- **Public pointwise fixed-`(H, k, a)` Layer-2 bridge** supporting key-dependent encodings
    (instantiated at fixed `enc = encOfPk (c.base.pk k)`) and `Hout`-dependent label checks
    `checkL : (OutPreimage → HashOut) → P → M × (S × L) → (Fin d → Scalar) → G → Bool`
    (instantiated with the literal BIP-143 non-`SIGHASH_ALL` digest tables in `SingleRO.lean`). -/
theorem layer2_fixed_bound_gen {d : Nat}
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage]
    [Fintype HashOut] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (hencOut : Function.Injective enc.encodeOut)
    (hencSig : Function.Injective enc.encodeSig)
    (checkL : (OutPreimage → HashOut) → P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (rule : WinRule M (S × L) G)
    {E : Nat} (spec : HonestSignSpec X V K M S L (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ KdfIdx)
    (budget : Layer2Budget)
    (H : X → V) (k : K)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (hKdfOK : a.KdfWithin Layer2Move.KdfWithin budget.qKdf)
    (hOutOK : a.OutWithin Layer2Move.OutWithin budget.qOut)
    (hSigOK : a.SigWithin Layer2Move.SigWithin budget.qSig) :
    let nOut := budget.qOut + E + 1
    Pr{let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                      (OutPreimage → HashOut) × (SigPreimage → RawDigest) × Seed)}[
      let o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L :=
        { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
      let chal := layer2Chal enc red o.Hout o.Hsig
      match a.run o with
      | .output m ρ g => verifyWith c (checkL o.Hout) o.H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let ss : Fin E → S := fun e => o.HkdfSalt (rest.2.2.2.2, embedIdx e)
        let μs : Fin E → L := fun e => o.HkdfMask (rest.2.2.2.2, embedIdx e)
        let rep := spec.sign o.H chal k m ss μs
        let out := (next rep).run o
        rule m rep out ∧ verifyWith c (checkL o.Hout) o.H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] ≤
    Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
       let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
       let Hout ← $ᵗ (OutPreimage → HashOut)
       let Hfib ← $ᵗ (SigPreimage → red.Fiber)
       let HsigS ← $ᵗ (SigPreimage → Scalar)
       let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
       let ss ← $ᵗ (Fin E → S)
       let μs ← $ᵗ (Fin E → L)}[
      let t := translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS a
      match t.run H chal with
      | .output m ρ g => verifyWith c (checkL Hout) H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let rep := spec.sign H chal k m ss μs
        let out := (next rep).run H chal
        rule m rep out ∧ verifyWith c (checkL Hout) H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] +
    (budget.qKdf : ℝ≥0∞) / Fintype.card Seed +
    ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / Fintype.card HashOut +
    ((budget.qSig + d * spec.tries + d : ℕ) : ℝ≥0∞) * red.bias :=
  layer2_fixed_bound_full c enc red hencOut hencSig
    (fun _ _ Hout _ _ => checkL Hout) (fun _ _ Hout _ _ _ _ => checkL Hout)
    rule spec embedIdx budget H k a hKdfOK hOutOK hSigOK
    (fun _ _ _ _ _ _ => by dsimp only; rcases a.trace _ [] with ⟨mv, _, _, _, _⟩; cases mv <;> intro _ <;> rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by cases a.run _ <;> rfl)

end Layer2Engine

/-! ### 8. Concrete Literal BIP-143 Byte-Layout Satisfiability Proofs -/

section Bip143ByteLayoutProofs

theorem uint8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.ofNat, UInt8.toNat]

theorem le16_length (n : Nat) : (le16 n).length = 2 := rfl
theorem le32_length (n : UInt32) : (le32 n).length = 4 := rfl
theorem le64_length (n : UInt64) : (le64 n).length = 8 := rfl
theorem bytes32ToList_length (b : Bytes32) : (bytes32ToList b).length = 32 := by
  simp [bytes32ToList]
theorem bytes36ToList_length (b : Bytes36) : (bytes36ToList b).length = 36 := by
  simp [bytes36ToList]

theorem bytes32ToList_inj : Function.Injective bytes32ToList := by
  intro a b h
  exact List.ofFn_injective h

theorem le16_inj {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
    (h : le16 a = le16 b) : a = b := by
  unfold le16 at h
  simp only [List.cons.injEq, and_true] at h
  have h0 := congrArg UInt8.toNat h.1
  have h1 := congrArg UInt8.toNat h.2
  simp only [uint8_ofNat_toNat, Nat.mod_mod] at h0 h1
  omega

theorem le32_inj : Function.Injective le32 := by
  intro a b h
  unfold le32 at h
  simp only [List.cons.injEq, and_true] at h
  have h0 := congrArg UInt8.toNat h.1
  have h1 := congrArg UInt8.toNat h.2.1
  have h2 := congrArg UInt8.toNat h.2.2.1
  have h3 := congrArg UInt8.toNat h.2.2.2
  simp only [uint8_ofNat_toNat, Nat.mod_mod] at h0 h1 h2 h3
  have ha : a.toNat < 2 ^ 32 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 32 := b.toBitVec.isLt
  have hrecon (n : Nat) (hn : n < 2 ^ 32) :
      n = n % 256 + 256 * ((n / 256) % 256) + 65536 * ((n / 65536) % 256) +
          16777216 * ((n / 16777216) % 256) := by omega
  have heq : a.toNat = b.toNat := by
    rw [hrecon a.toNat ha, hrecon b.toNat hb, h0, h1, h2, h3]
  exact UInt32.ext heq

theorem le64_inj : Function.Injective le64 := by
  intro a b h
  unfold le64 at h
  simp only [List.cons.injEq, and_true] at h
  have h0 := congrArg UInt8.toNat h.1
  have h1 := congrArg UInt8.toNat h.2.1
  have h2 := congrArg UInt8.toNat h.2.2.1
  have h3 := congrArg UInt8.toNat h.2.2.2.1
  have h4 := congrArg UInt8.toNat h.2.2.2.2.1
  have h5 := congrArg UInt8.toNat h.2.2.2.2.2.1
  have h6 := congrArg UInt8.toNat h.2.2.2.2.2.2.1
  have h7 := congrArg UInt8.toNat h.2.2.2.2.2.2.2
  simp only [uint8_ofNat_toNat, Nat.mod_mod] at h0 h1 h2 h3 h4 h5 h6 h7
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have hrecon (n : Nat) (hn : n < 2 ^ 64) :
      n = n % 256 + 256 * ((n / 256) % 256) + 65536 * ((n / 65536) % 256) +
          16777216 * ((n / 16777216) % 256) + 4294967296 * ((n / 4294967296) % 256) +
          1099511627776 * ((n / 1099511627776) % 256) +
          281474976710656 * ((n / 281474976710656) % 256) +
          72057594037927936 * ((n / 72057594037927936) % 256) := by omega
  have heq : a.toNat = b.toNat := by
    rw [hrecon a.toNat ha, hrecon b.toNat hb, h0, h1, h2, h3, h4, h5, h6, h7]
  exact UInt64.ext heq

theorem append_inj_of_len_eq {α : Type} {a b c d : List α}
    (h : a ++ c = b ++ d) (hlen : a.length = b.length) : a = b ∧ c = d :=
  List.append_inj h hlen

theorem append_inj_right_of_len_eq {α : Type} {a b c d : List α}
    (h : a ++ c = b ++ d) (hlen : c.length = d.length) : a = b ∧ c = d := by
  have htot := congrArg List.length h
  simp only [List.length_append] at htot
  exact List.append_inj h (by omega)

/-- Bitcoin's CompactSize (`compactSize`) is prefix-free on all `n < 2 ^ 64`. -/
theorem compactSize_prefix_free {n₁ n₂ : Nat} {r₁ r₂ : List UInt8}
    (h₁ : n₁ < 2 ^ 64) (h₂ : n₂ < 2 ^ 64)
    (heq : compactSize n₁ ++ r₁ = compactSize n₂ ++ r₂) :
    n₁ = n₂ ∧ r₁ = r₂ := by
  unfold compactSize at heq
  split_ifs at heq with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  all_goals simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
  · have hbyte := congrArg UInt8.toNat heq.1
    rw [uint8_ofNat_toNat, uint8_ofNat_toNat] at hbyte
    exact ⟨by omega, heq.2⟩
  · have hbyte := congrArg UInt8.toNat heq.1
    rw [uint8_ofNat_toNat] at hbyte
    have : (0xfd : UInt8).toNat = 253 := rfl
    omega
  · have hbyte := congrArg UInt8.toNat heq.1
    rw [uint8_ofNat_toNat] at hbyte
    have : (0xfe : UInt8).toNat = 254 := rfl
    omega
  · have hbyte := congrArg UInt8.toNat heq.1
    rw [uint8_ofNat_toNat] at hbyte
    have : (0xff : UInt8).toNat = 255 := rfl
    omega
  · have hbyte := congrArg UInt8.toNat heq.1
    rw [uint8_ofNat_toNat] at hbyte
    have : (0xfd : UInt8).toNat = 253 := rfl
    omega
  · obtain ⟨hle, hr⟩ := append_inj_of_len_eq heq.2 (by rw [le16_length, le16_length])
    exact ⟨le16_inj (by omega) (by omega) hle, hr⟩
  · exact absurd heq.1 (by decide)
  · exact absurd heq.1 (by decide)
  · have hbyte := congrArg UInt8.toNat heq.1
    rw [uint8_ofNat_toNat] at hbyte
    have : (0xfe : UInt8).toNat = 254 := rfl
    omega
  · exact absurd heq.1 (by decide)
  · obtain ⟨hle, hr⟩ := append_inj_of_len_eq heq.2 (by rw [le32_length, le32_length])
    have hu := congrArg UInt32.toNat (le32_inj hle)
    simp only [UInt32.toNat_ofNat'] at hu
    exact ⟨by omega, hr⟩
  · exact absurd heq.1 (by decide)
  · have hbyte := congrArg UInt8.toNat heq.1
    rw [uint8_ofNat_toNat] at hbyte
    have : (0xff : UInt8).toNat = 255 := rfl
    omega
  · exact absurd heq.1 (by decide)
  · exact absurd heq.1 (by decide)
  · obtain ⟨hle, hr⟩ := append_inj_of_len_eq heq.2 (by rw [le64_length, le64_length])
    have hu := congrArg UInt64.toNat (le64_inj hle)
    simp only [UInt64.toNat_ofNat'] at hu
    exact ⟨by omega, hr⟩

/-- Serialization of one `Bip143TxOut` is prefix-free. -/
theorem serializeTxOut_prefix_free {o₁ o₂ : Bip143TxOut} {r₁ r₂ : List UInt8}
    (heq : serializeTxOut o₁ ++ r₁ = serializeTxOut o₂ ++ r₂) :
    o₁ = o₂ ∧ r₁ = r₂ := by
  unfold serializeTxOut at heq
  simp only [List.append_assoc] at heq
  obtain ⟨hv, hrest1⟩ := append_inj_of_len_eq heq (by rw [le64_length, le64_length])
  have hval : o₁.value = o₂.value := le64_inj hv
  obtain ⟨hlen, hrest2⟩ := compactSize_prefix_free o₁.spk_lt o₂.spk_lt hrest1
  obtain ⟨hspk, hr⟩ := append_inj_of_len_eq hrest2 hlen
  cases o₁; cases o₂
  simp only at hval hspk
  subst hval; subst hspk
  exact ⟨rfl, hr⟩

/-- `serializeOutputs` (`outputs_bytes` in `crates/lygos-qsb/src/tx.rs`) is injective on
    all payment output lists. -/
theorem serializeOutputs_injective : Function.Injective serializeOutputs := by
  intro m₁
  induction m₁ with
  | nil =>
    intro m₂ h
    cases m₂ with
    | nil => rfl
    | cons o₂ rest₂ =>
      have hlen := congrArg List.length h
      simp only [serializeOutputs, List.flatMap_nil, List.flatMap_cons, List.length_nil,
        List.length_append, serializeTxOut, le64_length] at hlen
      omega
  | cons o₁ rest₁ ih =>
    intro m₂ h
    cases m₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp only [serializeOutputs, List.flatMap_nil, List.flatMap_cons, List.length_nil,
        List.length_append, serializeTxOut, le64_length] at hlen
      omega
    | cons o₂ rest₂ =>
      simp only [serializeOutputs, List.flatMap_cons] at h
      obtain ⟨ho, hrest⟩ := serializeTxOut_prefix_free h
      rw [ho, ih hrest]

theorem serializeNonceOut_length (salt : Bytes32) :
    (serializeNonceOut salt).length = 43 := by
  simp [serializeNonceOut, le64_length, bytes32ToList_length]

private theorem serializeNonceOut_injective : Function.Injective serializeNonceOut := by
  intro s₁ s₂ h
  unfold serializeNonceOut at h
  simp only [List.append_assoc] at h
  obtain ⟨-, h1⟩ := append_inj_of_len_eq h rfl
  obtain ⟨-, h2⟩ := append_inj_of_len_eq h1 rfl
  exact bytes32ToList_inj h2

/-- Literal `bip143EncodeOut` (`outputs_bytes(m) ++ nonce_output(s)`) is globally
    injective in `(m, s)`. -/
theorem bip143EncodeOut_injective : Function.Injective bip143EncodeOut := by
  rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ h
  dsimp only [bip143EncodeOut] at h
  obtain ⟨hm, hs⟩ := append_inj_right_of_len_eq h
    (by rw [serializeNonceOut_length, serializeNonceOut_length])
  exact Prod.ext (serializeOutputs_injective hm) (serializeNonceOut_injective hs)

/-- Literal `bip143EncodeSig ctx` (matching `bip143_preimage` at `tx.rs:141` byte-for-byte
    for a fixed vault context `ctx`) is globally injective in `(i, hashOutputs, locktime)`! -/
theorem bip143EncodeSig_injective {d : Nat} (ctx : Bip143VaultContext d) :
    Function.Injective (bip143EncodeSig ctx) := by
  rintro ⟨i₁, h₁, lt₁⟩ ⟨i₂, h₂, lt₂⟩ heq
  dsimp only [bip143EncodeSig] at heq
  -- Strip the fixed 104-byte leading prefix (`version || hashPrevouts || hashSequence || outpoint`).
  have h1 :
      (compactSize (ctx.scriptCodes i₁).length ++ ctx.scriptCodes i₁ ++
        le64 ctx.amount ++ le32 ctx.sequence) ++
      (bytes32ToList h₁ ++ le32 lt₁ ++ le32 ctx.hashType) =
      (compactSize (ctx.scriptCodes i₂).length ++ ctx.scriptCodes i₂ ++
        le64 ctx.amount ++ le32 ctx.sequence) ++
      (bytes32ToList h₂ ++ le32 lt₂ ++ le32 ctx.hashType) := by
    have hpre :
        (le32 ctx.version ++ bytes32ToList ctx.hashPrevouts ++
          bytes32ToList ctx.hashSequence ++ bytes36ToList ctx.outpoint) ++
        ((compactSize (ctx.scriptCodes i₁).length ++ ctx.scriptCodes i₁ ++
          le64 ctx.amount ++ le32 ctx.sequence) ++
         (bytes32ToList h₁ ++ le32 lt₁ ++ le32 ctx.hashType)) =
        (le32 ctx.version ++ bytes32ToList ctx.hashPrevouts ++
          bytes32ToList ctx.hashSequence ++ bytes36ToList ctx.outpoint) ++
        ((compactSize (ctx.scriptCodes i₂).length ++ ctx.scriptCodes i₂ ++
          le64 ctx.amount ++ le32 ctx.sequence) ++
         (bytes32ToList h₂ ++ le32 lt₂ ++ le32 ctx.hashType)) := by
      simpa only [List.append_assoc] using heq
    exact List.append_cancel_left hpre
  -- Split off the fixed-length 40-byte tail (`hashOutputs || locktime || hashType`).
  have htail_len :
      (bytes32ToList h₁ ++ le32 lt₁ ++ le32 ctx.hashType).length =
      (bytes32ToList h₂ ++ le32 lt₂ ++ le32 ctx.hashType).length := by
    simp [bytes32ToList_length, le32_length]
  obtain ⟨hmid, htail⟩ := append_inj_right_of_len_eq h1 htail_len
  -- Extract `h₁ = h₂` and `lt₁ = lt₂` from the 40-byte tail.
  simp only [List.append_assoc] at htail
  obtain ⟨hh, hlt_ht⟩ := append_inj_of_len_eq htail
    (by rw [bytes32ToList_length, bytes32ToList_length])
  obtain ⟨hlt, -⟩ := append_inj_of_len_eq hlt_ht (by rw [le32_length, le32_length])
  have hh_eq : h₁ = h₂ := bytes32ToList_inj hh
  have hlt_eq : lt₁ = lt₂ := le32_inj hlt
  -- Extract `i₁ = i₂` from the script-code segment via `compactSize_prefix_free` and `scriptCodes_inj`.
  have hsc_pref :
      compactSize (ctx.scriptCodes i₁).length ++
        (ctx.scriptCodes i₁ ++ (le64 ctx.amount ++ le32 ctx.sequence)) =
      compactSize (ctx.scriptCodes i₂).length ++
        (ctx.scriptCodes i₂ ++ (le64 ctx.amount ++ le32 ctx.sequence)) := by
    simpa only [List.append_assoc] using hmid
  obtain ⟨hsc_len, hsc_rest⟩ :=
    compactSize_prefix_free (ctx.scriptCodes_lt i₁) (ctx.scriptCodes_lt i₂) hsc_pref
  obtain ⟨hsc_eq, -⟩ := append_inj_of_len_eq hsc_rest hsc_len
  have hi_eq : i₁ = i₂ := ctx.scriptCodes_inj hsc_eq
  rw [hi_eq, hh_eq, hlt_eq]

/-- Mode 5 witness-script suffixes obtained by cutting a fixed witness script `ws` at
    strictly increasing `OP_CODESEPARATOR` positions are pairwise distinct (so
    `Bip143VaultContext.scriptCodes_inj` holds automatically). -/
theorem mode5_scriptCodes_injective (ws : List UInt8) {d : Nat}
    (pos : Fin d → Nat) (hmono : StrictMono pos) (hle : ∀ i, pos i ≤ ws.length) :
    Function.Injective (fun i : Fin d => ws.drop (pos i)) := by
  intro i₁ i₂ heq
  have hlen := congrArg List.length heq
  simp only [List.length_drop] at hlen
  have h1 := hle i₁
  have h2 := hle i₂
  have hpos : pos i₁ = pos i₂ := by omega
  exact hmono.injective hpos

/-- Any BIP-143 sighash preimage with a non-matching sighash type (`ht ≠ ctx.hashType`,
    e.g. `SIGHASH_NONE`, `SIGHASH_SINGLE`, or `ANYONECANPAY` against `SIGHASH_ALL`) is
    disjoint from every canonical fixed-vault preimage `bip143EncodeSig ctx`. -/
theorem bip143EncodeSig_nonAll_disjoint {d : Nat} (ctx : Bip143VaultContext d)
    (prefixBytes : List UInt8) (ht : UInt32) (hne : ht ≠ ctx.hashType) :
    ∀ x : Fin d × Bytes32 × UInt32, bip143EncodeSig ctx x ≠ prefixBytes ++ le32 ht := by
  rintro ⟨i, h, lt⟩ heq
  dsimp only [bip143EncodeSig] at heq
  have htail := (append_inj_right_of_len_eq heq (by rw [le32_length, le32_length])).2
  exact hne (le32_inj htail).symm

/-- `toBoundedBytes` is injective on byte lists of length `≤ maxLen`. -/
theorem toBoundedBytes_injective {maxLen : Nat}
    {a b : List UInt8} (ha : a.length ≤ maxLen) (hb : b.length ≤ maxLen)
    (heq : toBoundedBytes a ha = toBoundedBytes b hb) : a = b := by
  unfold toBoundedBytes at heq
  have hlen : a.length = b.length := congrArg (fun x : BoundedBytes maxLen => x.1.val) heq
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hfn : ∀ {x y : BoundedBytes maxLen}, x = y →
      ∀ (j : Nat) (h₁ : j < x.1.val) (h₂ : j < y.1.val), x.2 ⟨j, h₁⟩ = y.2 ⟨j, h₂⟩ := by
    rintro x _ rfl j h₁ h₂
    rfl
  exact hfn heq i hi₁ hi₂

/-- Finite bounded-size instantiation of `Layer2Encoding` using the literal BIP-143 byte
    layout (exhibiting a concrete `Fintype`-compatible encoding with `prBadEncoding = 0`). -/
def bip143BoundedEncoding {d maxOut maxSig : Nat} (ctx : Bip143VaultContext d)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxSig) :
    Layer2Encoding {m : List Bip143TxOut // (serializeOutputs m).length + 43 ≤ maxOut}
      Bytes32 UInt32 (BoundedBytes maxOut) Bytes32 (BoundedBytes maxSig) d where
  encodeOut ms :=
    toBoundedBytes (bip143EncodeOut (ms.1.1, ms.2)) (by
      have h := ms.1.2
      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]
      exact h)
  encodeSig x :=
    toBoundedBytes (bip143EncodeSig ctx x) (hSigBound x)

theorem bip143BoundedEncoding_satisfiable {d maxOut maxSig : Nat} (ctx : Bip143VaultContext d)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxSig) :
    Function.Injective (bip143BoundedEncoding (maxOut := maxOut) ctx hSigBound).encodeOut ∧
    Function.Injective (bip143BoundedEncoding (maxOut := maxOut) ctx hSigBound).encodeSig ∧
    prBadEncoding (bip143BoundedEncoding (maxOut := maxOut) ctx hSigBound) = 0 := by
  have hOut : Function.Injective (bip143BoundedEncoding (maxOut := maxOut) ctx hSigBound).encodeOut := by
    rintro ⟨⟨m₁, hm₁⟩, s₁⟩ ⟨⟨m₂, hm₂⟩, s₂⟩ h
    dsimp only [bip143BoundedEncoding] at h
    have heq := bip143EncodeOut_injective (toBoundedBytes_injective _ _ h)
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Subtype.ext heq.1) heq.2
  have hSig : Function.Injective (bip143BoundedEncoding (maxOut := maxOut) ctx hSigBound).encodeSig := by
    intro x₁ x₂ h
    dsimp only [bip143BoundedEncoding] at h
    exact bip143EncodeSig_injective ctx (toBoundedBytes_injective _ _ h)
  refine ⟨hOut, hSig, ?_⟩
  unfold prBadEncoding badEncoding
  simp [hOut, hSig]

end Bip143ByteLayoutProofs

/-! ### 9. W3 Layer-2 Theorems -/

section FrozenLayer2Theorems

variable {X V K P N S_sig M S L G : Type} {t : Nat}
variable {Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest Scalar : Type}

/-- **Owner: W3 (`Layer2.lean`) — Theorem F (`Layer2SimulationStmt`).**
    Every Layer-2 public-hash adversary `adv` within `budget` (fixed-vault `d`-suffix
    BIP-143, raw digests reduced via `red`) simulates to a Layer-1 adversary `A₁` over
    `Fin d → Scalar` with `ChalBudget A₁ budget.qSig` and `HashBudget A₁ budget.qH`. -/
theorem layer2_simulation {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (rule : WinRule M (S × L) G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (embedIdx : Fin E ↪ KdfIdx)
    (budget : Layer2Budget)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    Layer2SimulationStmt c enc red rule act sched embedIdx budget adv := by
  intro hb
  refine ⟨translateAdversary enc red adv,
    (translateAdversary_budgets enc red budget adv hb).1,
    (translateAdversary_budgets enc red budget adv hb).2, ?_⟩
  by_cases henc : Function.Injective enc.encodeOut ∧ Function.Injective enc.encodeSig
  · have hsim := layer2_sim_gen c enc red henc.1 henc.2 rule (twoLevelSpec c act sched)
      embedIdx budget adv hb
    have hle :
        advLayer2 c enc red rule act sched embedIdx adv ≤
          advWith c rule (twoLevelSigner c act sched) (translateAdversary enc red adv) +
          prBadHashTranscript c enc red act sched embedIdx adv +
          prSeedHit c enc red act sched embedIdx adv +
          ((budget.qSig + d * sched.totalTries + d : ℕ) : ℝ≥0∞) * red.bias := hsim
    calc advLayer2 c enc red rule act sched embedIdx adv
        ≤ advWith c rule (twoLevelSigner c act sched) (translateAdversary enc red adv) +
          prBadHashTranscript c enc red act sched embedIdx adv +
          prSeedHit c enc red act sched embedIdx adv +
          ((budget.qSig + d * sched.totalTries + d : ℕ) : ℝ≥0∞) * red.bias := hle
      _ ≤ advWith c rule (twoLevelSigner c act sched) (translateAdversary enc red adv) +
          prBadEncoding enc +
          prBadHashTranscript c enc red act sched embedIdx adv +
          prSeedHit c enc red act sched embedIdx adv +
          ((budget.qSig + d * sched.totalTries + d : ℕ) : ℝ≥0∞) * red.bias := by
        have h0 : (0 : ℝ≥0∞) ≤ prBadEncoding enc := zero_le
        calc _ = advWith c rule (twoLevelSigner c act sched) (translateAdversary enc red adv) +
                 0 + prBadHashTranscript c enc red act sched embedIdx adv +
                 prSeedHit c enc red act sched embedIdx adv +
                 ((budget.qSig + d * sched.totalTries + d : ℕ) : ℝ≥0∞) * red.bias := by simp
          _ ≤ _ := by gcongr
  · have hbad : badEncoding enc := by
      unfold badEncoding
      by_contra h
      push Not at h
      exact henc h
    have hpr : prBadEncoding enc = 1 := by
      unfold prBadEncoding
      simp [hbad]
    have hle1 : advLayer2 c enc red rule act sched embedIdx adv ≤ 1 := prEvent_le_one _
    calc advLayer2 c enc red rule act sched embedIdx adv
        ≤ 1 := hle1
      _ = prBadEncoding enc := hpr.symm
      _ ≤ advWith c rule (twoLevelSigner c act sched) (translateAdversary enc red adv) +
          prBadEncoding enc := le_add_self
      _ ≤ _ := le_trans le_self_add (le_trans le_self_add le_self_add)

/-- **Owner: W3 (`Layer2.lean`).**
    Explicit upper bounds on the independently defined Layer-2 bad events:
    `prBadEncoding = 0`, `prSeedHit ≤ qKdf / |Seed|`, and
    `prBadHashTranscript ≤ (choose(nOut, 2) + qSig * nOut) / |HashOut|`. -/
theorem layer2_bad_bounds {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage]
    [Fintype HashOut] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (embedIdx : Fin E ↪ KdfIdx)
    (budget : Layer2Budget)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    Layer2BadBoundsStmt c enc red act sched embedIdx budget adv := by
  intro hencOut hencSig hb
  refine ⟨?_, ?_, ?_⟩
  · unfold prBadEncoding badEncoding
    simp [hencOut, hencSig]
  · exact prSeedHitGen_le c enc red (twoLevelSpec c act sched) embedIdx budget adv hb
  · exact prBadHashTranscriptGen_le c enc red hencSig (twoLevelSpec c act sched) embedIdx budget adv hb

/-- **Owner: W3 (`Layer2.lean`).**
    Analogous Layer-2 simulation bridge for KDF-derived `fresh` embedded via `ι : S ↪ S × L`
    on the exact same fixed-vault `d`-suffix BIP-143 model and `DigestReduction`,
    with `nOut = budget.qOut + T + 1` and `nSig = budget.qSig + d * T + d`. -/
theorem fresh_kdf_bridge {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage]
    [Fintype HashOut] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (rule : WinRule M (S × L) G)
    (ι : S ↪ S × L) {T : Nat} (embedIdx : Fin T ↪ KdfIdx)
    (budget : Layer2Budget)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    FreshKdfBridgeStmt c enc red rule ι embedIdx budget adv := by
  intro hencOut hencSig hb
  dsimp only
  refine ⟨translateAdversary enc red adv,
    (translateAdversary_budgets enc red budget adv hb).1,
    (translateAdversary_budgets enc red budget adv hb).2, ?_⟩
  have hsim := layer2_sim_gen c enc red hencOut hencSig rule (freshSpec c ι T) embedIdx budget adv hb
  have hseed := prSeedHitGen_le c enc red (freshSpec c ι T) embedIdx budget adv hb
  have hhash := prBadHashTranscriptGen_le c enc red hencSig (freshSpec c ι T) embedIdx budget adv hb
  have hsigner_eq :
      advWith c rule (fun H chal k m => do
        let ss ← $ᵗ (Fin T → S)
        let μs ← $ᵗ (Fin T → L)
        return (freshSpec c ι T).sign H chal k m ss μs) (translateAdversary enc red adv) =
      advWith c rule (freshSignerVia c ι T) (translateAdversary enc red adv) := by
    unfold advWith winProbWith freshSignerVia freshSpec
    refine prEvent_bind_congr' _ _ _ fun H =>
      prEvent_bind_congr' _ _ _ fun chal =>
      prEvent_bind_congr' _ _ _ fun k =>
      prEvent_bind_congr' _ _ _ fun a => ?_
    cases hrun : a.run H chal with
    | output m ρ g => rfl
    | request m next =>
      simp only [prEvent_norm]
      exact pr_add_unused ($ᵗ (Fin T → S)) _
  rw [hsigner_eq] at hsim
  have hAdv_eq :
      advLayer2Fresh c enc red rule ι embedIdx adv =
      Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
            (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
            (RawDigest := RawDigest) (S := S) (L := L)
         let k ← c.base.keygen o.H
         let a ← adv (c.base.pk k)
         let seed ← $ᵗ Seed}[
        let chal := layer2Chal enc red o.Hout o.Hsig
        match a.run o with
        | .output m ρ g => c.verify o.H chal (c.base.pk k) m ρ g = true
        | .request m next =>
          let ss : Fin T → S := fun e => o.HkdfSalt (seed, embedIdx e)
          let μs : Fin T → L := fun e => o.HkdfMask (seed, embedIdx e)
          let rep := (freshSpec c ι T).sign o.H chal k m ss μs
          let out := (next rep).run o
          rule m rep out ∧ c.verify o.H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] := rfl
  rw [hAdv_eq]
  calc _ ≤ advWith c rule (freshSignerVia c ι T) (translateAdversary enc red adv) +
           Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
                (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
                (RawDigest := RawDigest) (S := S) (L := L)
              let k ← c.base.keygen o.H
              let a ← adv (c.base.pk k)
              let seed ← $ᵗ Seed}[
             let tr := genTranscript enc red (freshSpec c ι T) embedIdx o k seed a
             badHashTranscript enc o.Hout tr.2.1 tr.2.2] +
           Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
                (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
                (RawDigest := RawDigest) (S := S) (L := L)
              let k ← c.base.keygen o.H
              let a ← adv (c.base.pk k)
              let seed ← $ᵗ Seed}[
             badSeedHit seed (genTranscript enc red (freshSpec c ι T) embedIdx o k seed a).1] +
           ((budget.qSig + d * T + d : ℕ) : ℝ≥0∞) * red.bias := hsim
    _ = advWith c rule (freshSignerVia c ι T) (translateAdversary enc red adv) +
        Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
             (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
             (RawDigest := RawDigest) (S := S) (L := L)
           let k ← c.base.keygen o.H
           let a ← adv (c.base.pk k)
           let seed ← $ᵗ Seed}[
          badSeedHit seed (genTranscript enc red (freshSpec c ι T) embedIdx o k seed a).1] +
        Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
             (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
             (RawDigest := RawDigest) (S := S) (L := L)
           let k ← c.base.keygen o.H
           let a ← adv (c.base.pk k)
           let seed ← $ᵗ Seed}[
          let tr := genTranscript enc red (freshSpec c ι T) embedIdx o k seed a
          badHashTranscript enc o.Hout tr.2.1 tr.2.2] +
        ((budget.qSig + d * T + d : ℕ) : ℝ≥0∞) * red.bias := by
      rw [add_right_comm (advWith _ _ _ _)]
    _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl hseed) hhash) le_rfl

/-- **Owner: W3 (`Layer2.lean`).**
    Concrete satisfiability of `Layer2Encoding` by the literal BIP-143 byte layout
    (`crates/lygos-qsb/src/tx.rs:141`) for any fixed vault context `ctx`. -/
theorem bip143_encoding_satisfiable {d : Nat} (ctx : Bip143VaultContext d) :
    Bip143EncodingSatisfiableStmt ctx := by
  refine ⟨bip143EncodeOut_injective, bip143EncodeSig_injective ctx, ?_⟩
  unfold prBadEncoding badEncoding bip143Encoding
  simp [bip143EncodeOut_injective, bip143EncodeSig_injective ctx]

end FrozenLayer2Theorems

end Introspection.Script.TwoLevel
