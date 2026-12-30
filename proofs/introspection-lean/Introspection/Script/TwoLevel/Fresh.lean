import Introspection.Script.TwoLevel.Basic
import Introspection.Script.Step1
import Introspection.Script.Step2
import Introspection.Script.Step3

/-! Common-game at-rest equality and embedded `fresh` security bounds (Workstream W1):
    proves `AtRestEqStmt`, `FreshEmbeddedBoundStmt`, and `FreshEmbeddedQueriesStmt`
    via the nonce-embedding route `ι : R₀ ↪ R`. -/

namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script
open scoped ENNReal

variable {X V K P N S_sig M R R₀ W G : Type} {t T : Nat}

/-! ## At-Rest Equality in the Common Game -/

/-- When `adv` never issues a signing request, `advWith` is independent of the signer. -/
theorem atRest_eq
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (rule : WinRule M R G) (s₁ s₂ : Signer X V K M R W G)
    (adv : Adversary X V P M R W G) :
    AtRestEqStmt c rule s₁ s₂ adv := by
  intro hnever
  unfold advWith
  refine prEvent_bind_congr' _ _ _ fun H =>
    prEvent_bind_congr' _ _ _ fun chal =>
    prEvent_bind_congr' _ _ _ fun k =>
    prEvent_bind_congr_of_support _ _ _ fun a ha => ?_
  have hna := hnever (c.base.pk k) a ha H chal
  unfold winProbWith
  cases hp : a.run H chal with
  | output m ρ g => rfl
  | request m next =>
    simp [hp] at hna

/-! ## Embedded `fresh` Helpers -/

section EmbeddedFresh

/-- Classical partial inverse of an injection `ι : R₀ ↪ R` applied to a list of labels. -/
noncomputable def preimageList (ι : R₀ ↪ R) (Ls : List R) : List R₀ := by
  classical
  exact Ls.filterMap fun r => if h : ∃ r₀, ι r₀ = r then some h.choose else none

theorem mem_preimageList (ι : R₀ ↪ R) (Ls : List R) (r₀ : R₀) (h : ι r₀ ∈ Ls) :
    r₀ ∈ preimageList ι Ls := by
  classical
  unfold preimageList
  rw [List.mem_filterMap]
  refine ⟨ι r₀, h, ?_⟩
  have hex : ∃ x, ι x = ι r₀ := ⟨r₀, rfl⟩
  simp only [dite_eq_left hex, Option.some.injEq]
  exact ι.injective hex.choose_spec

theorem length_preimageList_le (ι : R₀ ↪ R) (Ls : List R) :
    (preimageList ι Ls).length ≤ Ls.length := by
  classical
  exact List.length_filterMap_le _ _

theorem rounds_map_embed (c : Construction X V K P N S_sig t W G) (ι : R₀ ↪ R)
    (H : X → V) (k : K) (l : List (R₀ × W)) :
    c.rounds H k (l.map fun x => (ι x.1, x.2)) =
      (c.rounds H k l).map fun x => (ι x.1, x.2.1, x.2.2) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨r₀, w⟩ := x
    simp only [List.map_cons, Construction.rounds]
    cases hs : c.search H k w with
    | none => exact ih
    | some g => rfl

/-- Step 1 bad-event bound for nonces embedded via `ι : R₀ ↪ R`. -/
theorem bad_bound_via [DecidableEq M] [DecidableEq R] [Fintype R₀] [SampleableType R₀]
    (c : Construction X V K P N S_sig t W G) (ι : R₀ ↪ R)
    (H : X → V) (k : K) (a : Tree X V M R W G) (chal : M × R → W)
    (ws : Fin T → W) (Qc : Nat) (ha : a.Within Qc) :
    Pr{let ρs ← $ᵗ (Fin T → R₀)}[c.bad H chal k a (fun j => ι (ρs j)) ws] ≤
      saltError Qc T (Fintype.card R₀) := by
  classical
  cases hp : a.run H chal with
  | output m ρ g =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ρs h => ?_) zero_le
    unfold Construction.bad at h
    simp only [hp] at h
  | request m next =>
    obtain ⟨q', hq, hleaf⟩ := Strategy.within_run Move.Within H chal a Qc ha
    rw [hp] at hleaf
    have hpostlen (r : Option (R × G)) (chal' : M × R → W) :
        ((next r).labels H chal').length ≤ q' := by
      obtain ⟨q'', hq'', -⟩ := Strategy.within_run _ H chal' (next r) q' (hleaf r)
      omega
    let E₁ (ρs : Fin T → R₀) : Prop :=
      ∃ j, ρs j ∈ preimageList ι ((a.labels H chal).map Prod.snd)
    let E₂ (ρs : Fin T → R₀) : Prop := ¬ Function.Injective ρs
    let E₃ (ρs : Fin T → R₀) : Prop :=
      let r := c.rounds H k (List.ofFn fun j => (ι (ρs j), ws j))
      ∃ l ∈ (next (pub r)).labels H (patch chal m r),
        (∃ j, l = (m, ι (ρs j))) ∧ ∀ ρ g w, r = some (ρ, g, w) → l ≠ (m, ρ)
    have h₁ : Pr{let ρs ← $ᵗ (Fin T → R₀)}[E₁ ρs] ≤
        T * (((a.labels H chal).length : ℕ) / Fintype.card R₀) :=
      nonces_hit _ _ ((length_preimageList_le ι _).trans (by simp))
    have h₂ : Pr{let ρs ← $ᵗ (Fin T → R₀)}[E₂ ρs] ≤
        ((T * (T - 1) / 2 : ℕ) : ℝ≥0∞) * ((1 : ℕ) / Fintype.card R₀) := nonces_collide
    have h₃ : Pr{let ρs ← $ᵗ (Fin T → R₀)}[E₃ ρs] ≤ T * ((q' : ℝ≥0∞) / Fintype.card R₀) := by
      rcases c.rounds_cases (R := R) H k ws with hnone | ⟨js, g, hsome⟩
      · refine le_trans (prEvent_mono _ _ (fun ρs => ∃ j, ρs j ∈
            preimageList ι (((next none).labels H chal).map Prod.snd)) fun ρs h => ?_)
            (nonces_hit _ _ ((length_preimageList_le ι _).trans (by simpa using hpostlen none chal)))
        simp only [E₃, hnone (fun j => ι (ρs j)), pub, patch, Option.map_none] at h
        obtain ⟨l, hl, ⟨j, rfl⟩, -⟩ := h
        exact ⟨j, mem_preimageList ι _ _ (List.mem_map.mpr ⟨_, hl, rfl⟩)⟩
      · let F (ρs : Fin T → R₀) : List R₀ :=
          preimageList ι (((next (some (ι (ρs js), g))).labels H
            (Function.update chal (m, ι (ρs js)) (ws js))).map Prod.snd)
        have hstep (j : Fin T) :
            Pr{let ρs ← $ᵗ (Fin T → R₀)}[j ≠ js ∧ ρs j ∈ F ρs] ≤
              (q' : ℝ≥0∞) / Fintype.card R₀ := by
          by_cases hj : j = js
          · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ρs h => h.1 hj) zero_le
          · refine le_trans (prEvent_mono _ _ _ fun ρs h => h.2) (nonce_hit j F
              (fun ρs u => by simp only [F, Function.update_of_ne (Ne.symm hj)]) q'
              fun ρs => (length_preimageList_le ι _).trans (by simpa using hpostlen _ _))
        refine le_trans (prEvent_mono _ _ (fun ρs => ∃ j, j ≠ js ∧ ρs j ∈ F ρs)
          fun ρs h => ?_) ?_
        · simp only [E₃, hsome (fun j => ι (ρs j)), pub, patch, Option.map_some] at h
          obtain ⟨l, hl, ⟨j, rfl⟩, hne⟩ := h
          refine ⟨j, fun e => hne _ _ _ rfl (by rw [e]),
            mem_preimageList ι _ _ (List.mem_map.mpr ⟨_, hl, rfl⟩)⟩
        · simpa using prEvent_exists_le_card_mul ($ᵗ (Fin T → R₀))
            (fun j ρs => j ≠ js ∧ ρs j ∈ F ρs) hstep
    calc
      _ ≤ Pr{let ρs ← $ᵗ (Fin T → R₀)}[(E₁ ρs ∨ E₂ ρs) ∨ E₃ ρs] := by
        refine prEvent_mono _ _ _ fun ρs h => ?_
        unfold Construction.bad at h
        simp only [hp] at h
        rcases h with ⟨l, hl, j, rfl⟩ | h | h
        · exact Or.inl (Or.inl ⟨j, mem_preimageList ι _ _ (List.mem_map.mpr ⟨_, hl, rfl⟩)⟩)
        · exact Or.inl (Or.inr fun hinj => h (ι.injective.comp hinj))
        · exact Or.inr h
      _ ≤ T * (((a.labels H chal).length : ℕ) / Fintype.card R₀) +
          ((T * (T - 1) / 2 : ℕ) : ℝ≥0∞) * ((1 : ℕ) / Fintype.card R₀) +
          T * ((q' : ℝ≥0∞) / Fintype.card R₀) :=
        (prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans
          (add_le_add h₁ h₂)) h₃)
      _ = saltError Qc T (Fintype.card R₀) := by
        unfold saltError
        rw [← hq]
        simp only [div_eq_mul_inv]
        push_cast
        ring

/-- Step 1 for nonces embedded via `ι : R₀ ↪ R`. -/
theorem step1_via [Fintype M] [Fintype R] [Fintype R₀]
    [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R₀]
    (c : Construction X V K P N S_sig t W G) (ι : R₀ ↪ R)
    (H : X → V) (k : K) (a : Tree X V M R W G) (T Qc : Nat) (ha : a.Within Qc) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R₀)}[
      c.wins H chal k (fun j => ι (ρs j)) a] ≤
      Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R₀); let ws ← $ᵗ (Fin T → W)}[
        c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ι (ρs j), ws j)))] +
      saltError Qc T (Fintype.card R₀) := by
  calc
    _ = Pr{let ρs ← $ᵗ (Fin T → R₀); let chal ← $ᵗ (M × R → W)}[
          c.wins H chal k (fun j => ι (ρs j)) a] :=
      pr_swap _ _ _
    _ = Pr{let ρs ← $ᵗ (Fin T → R₀); let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin T → W)}[
          c.wins H (exchange H a (fun j => ι (ρs j)) (chal, ws)).1 k (fun j => ι (ρs j)) a] := by
      refine prEvent_bind_congr' _ _ _ fun ρs => ?_
      have hb : Function.Bijective (Function.uncurry fun (chal : M × R → W)
          (ws : Fin T → W) => exchange H a (fun j => ι (ρs j)) (chal, ws)) :=
        exchange_bijective H a (fun j => ι (ρs j))
      rw [← SampleableType.prEvent_uniformSample_fst (β := Fin T → W)
        (fun chal => c.wins H chal k (fun j => ι (ρs j)) a)]
      exact (SampleableType.prEvent_uniformSample_pair_of_bijective hb
        (fun z => c.wins H z.1 k (fun j => ι (ρs j)) a)).symm
    _ ≤ Pr{let ρs ← $ᵗ (Fin T → R₀); let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin T → W)}[
          c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ι (ρs j), ws j))) ∨
            c.bad H chal k a (fun j => ι (ρs j)) ws] :=
      prEvent_bind_mono' _ _ _ fun ρs _ => prEvent_bind_mono' _ _ _ fun chal _ =>
        prEvent_mono _ _ _ fun ws h => c.wins_exchange H k a (fun j => ι (ρs j)) chal ws h
    _ ≤ Pr{let ρs ← $ᵗ (Fin T → R₀); let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin T → W)}[
          c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ι (ρs j), ws j)))] +
        Pr{let ρs ← $ᵗ (Fin T → R₀); let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin T → W)}[
          c.bad H chal k a (fun j => ι (ρs j)) ws] := by
      have h := prEvent_or_le
        (do
          let ρs ← $ᵗ (Fin T → R₀)
          let chal ← $ᵗ (M × R → W)
          let ws ← $ᵗ (Fin T → W)
          pure (ρs, chal, ws) : ProbComp _)
        (fun z => c.idealWin H z.2.1 k a (c.rounds H k (List.ofFn fun j => (ι (z.1 j), z.2.2 j))))
        (fun z => c.bad H z.2.1 k a (fun j => ι (z.1 j)) z.2.2)
      simpa only [prEvent_norm] using h
    _ = Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R₀); let ws ← $ᵗ (Fin T → W)}[
          c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ι (ρs j), ws j)))] +
        Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin T → W); let ρs ← $ᵗ (Fin T → R₀)}[
          c.bad H chal k a (fun j => ι (ρs j)) ws] := by
      rw [pr_swap_first, pr_rotate ($ᵗ (Fin T → R₀)) ($ᵗ (M × R → W)) ($ᵗ (Fin T → W))
        fun ρs chal ws => c.bad H chal k a (fun j => ι (ρs j)) ws]
    _ ≤ _ := by
      gcongr
      exact prEvent_bind_le' _ _ _ fun chal _ => prEvent_bind_le' _ _ _ fun ws _ =>
        bad_bound_via c ι H k a chal ws Qc ha

/-- Keygen-scoped `rounds_dominated` over nonce space `R₀`. -/
theorem rounds_dominated_onKeygen [SampleableType W] [SampleableType R₀]
    (c : Construction X V K P N S_sig t W G)
    (sim : Simulator X V P N S_sig t G W) (Γ : ℝ≥0∞)
    (hΓ : SimulatableOnKeygen c sim Γ) (H : X → V) (k : K)
    (hk : GeneratedKey c H k) (E : Option (R₀ × G × W) → Prop)
    (ι0 : ℝ≥0∞) (hι : E none → 1 ≤ ι0) (n : Nat) :
    Pr{let rs ← $ᵗ (Fin n → R₀ × W)}[E (c.rounds H k (List.ofFn rs))] ≤
      Γ * Pr{let ρ ← $ᵗ R₀; let s ← sim (c.base.pk k)}[
        ∃ o ∈ c.simOut H k s, E (some (ρ, o.1, o.2))] + ι0 := by
  set P₁ := Pr{let ρ ← $ᵗ R₀; let s ← sim (c.base.pk k)}[
        ∃ o ∈ c.simOut H k s, E (some (ρ, o.1, o.2))] with hP₁
  induction n with
  | zero =>
    by_cases hE : E none
    · exact (prEvent_le_one _).trans ((hι hE).trans le_add_self)
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun rs h => hE ?_) zero_le
      simpa [Construction.rounds] using h
  | succ n ih =>
    set θ := successProb c H k with hθ
    set θ' := Pr{let w ← $ᵗ W}[¬ (c.search H k w).isSome] with hθ'
    have hsum : θ + θ' ≤ 1 := by
      rw [hθ, successProb, hθ', prEvent_add_prEvent_not_eq_prEvent_true]
      exact prEvent_le_one _
    let A (x : R₀ × W) : Prop := ∃ g, c.search H k x.2 = some g ∧ E (some (x.1, g, x.2))
    let B (x : R₀ × W) : Prop := ¬ (c.search H k x.2).isSome
    let C (rs : Fin n → R₀ × W) : Prop := E (c.rounds H k (List.ofFn rs))
    have hA : Pr{let x ← $ᵗ (R₀ × W)}[A x] ≤ Γ * θ * P₁ := by
      rw [SampleableType.prEvent_uniformSample_prod, hP₁]
      refine prEvent_bind_le_const_mul _ _ _ _ fun ρ _ => ?_
      exact hΓ.dominates H k hk {o | E (some (ρ, o.1, o.2))}
    have hB : Pr{let x ← $ᵗ (R₀ × W)}[B x] = θ' := by
      rw [SampleableType.prEvent_uniformSample_prod]
      exact OracleComp.prEvent_bind_const ($ᵗ R₀ : ProbComp R₀)
        ((fun w => ¬ (c.search H k w).isSome) <$> ($ᵗ W : ProbComp W))
    calc
      _ = Pr{let x ← $ᵗ (R₀ × W); let rs ← $ᵗ (Fin n → R₀ × W)}[
            E (c.rounds H k (List.ofFn (Fin.cons x rs : Fin (n+1) → R₀ × W)))] :=
        prEvent_uniformSample_finCons _
      _ ≤ Pr{let x ← $ᵗ (R₀ × W); let rs ← $ᵗ (Fin n → R₀ × W)}[A x ∨ (B x ∧ C rs)] := by
        refine prEvent_bind_mono' _ _ _ fun x _ => prEvent_mono _ _ _ fun rs h => ?_
        obtain ⟨ρ, w⟩ := x
        rw [List.ofFn_cons] at h
        cases hs : c.search H k w with
        | none =>
          have e : c.rounds H k ((ρ, w) :: List.ofFn rs) = c.rounds H k (List.ofFn rs) := by
            simp only [Construction.rounds, hs]
          rw [e] at h
          exact Or.inr ⟨by simp [B, hs], h⟩
        | some g =>
          have e : c.rounds H k ((ρ, w) :: List.ofFn rs) = some (ρ, g, w) := by
            simp only [Construction.rounds, hs]
          rw [e] at h
          exact Or.inl ⟨g, hs, h⟩
      _ ≤ Pr{let x ← $ᵗ (R₀ × W); let rs ← $ᵗ (Fin n → R₀ × W)}[A x] +
          Pr{let x ← $ᵗ (R₀ × W); let rs ← $ᵗ (Fin n → R₀ × W)}[B x ∧ C rs] := by
        have h := prEvent_or_le
          (do let x ← $ᵗ (R₀ × W); let rs ← $ᵗ (Fin n → R₀ × W); pure (x, rs) : ProbComp _)
          (fun z => A z.1) (fun z => B z.1 ∧ C z.2)
        simpa only [prEvent_norm] using h
      _ ≤ Γ * θ * P₁ + θ' * (Γ * P₁ + ι0) := by
        refine add_le_add ((pr_drop_le _ _ A).trans hA) ?_
        rw [prEvent_bind_bind_and, hB]
        gcongr
      _ = (θ + θ') * (Γ * P₁) + θ' * ι0 := by ring
      _ ≤ 1 * (Γ * P₁) + 1 * ι0 := by
        gcongr
        exact le_trans le_add_self hsum
      _ = _ := by rw [one_mul, one_mul]

/-- Step 2 for embedded `fresh` via `ι : R₀ ↪ R` on a generated key. -/
theorem step2_via [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R₀]
    (c : Construction X V K P N S_sig t W G) (ι : R₀ ↪ R)
    (sim : Simulator X V P N S_sig t G W) (Γ : ℝ≥0∞)
    (hΓ : SimulatableOnKeygen c sim Γ) (H : X → V) (k : K) (hk : GeneratedKey c H k)
    (a : Tree X V M R W G) (chal : M × R → W) (T : Nat) :
    Pr{let rs ← $ᵗ (Fin T → R₀ × W)}[
      c.badH H chal k a (c.rounds H k (List.ofFn fun j => (ι (rs j).1, (rs j).2)))] ≤
      Γ * Pr{let r₀ ← $ᵗ R₀; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal (ι r₀) s a)] +
      prEvent (pure (Malleable.wins c.base H k (c.botTree chal a)) : ProbComp Prop) := by
  classical
  let mapR : Option (R₀ × G × W) → Option (R × G × W) :=
    Option.map fun x => (ι x.1, x.2.1, x.2.2)
  have hmap (rs : Fin T → R₀ × W) :
      c.rounds H k (List.ofFn fun j => (ι (rs j).1, (rs j).2)) =
        mapR (c.rounds H k (List.ofFn rs)) := by
    have hlist : (List.ofFn fun j => (ι (rs j).1, (rs j).2)) =
        (List.ofFn rs).map fun x => (ι x.1, x.2) := by
      simp [List.map_ofFn, Function.comp_def]
    rw [hlist]
    exact rounds_map_embed c ι H k (List.ofFn rs)
  simp_rw [hmap]
  refine (rounds_dominated_onKeygen c sim Γ hΓ H k hk (fun r => c.badH H chal k a (mapR r))
    (prEvent (pure (Malleable.wins c.base H k (c.botTree chal a)) : ProbComp Prop)) ?_ T).trans ?_
  · intro h
    simp [mapR] at h
    simp [c.wins_botTree H k chal a h]
  · gcongr
    refine prEvent_bind_mono' _ _ _ fun r₀ _ => prEvent_mono_of_support _ _ _ fun s hs h => ?_
    obtain ⟨g, w, hrun⟩ := hΓ.requests H k hk s hs
    obtain ⟨o, ho, hE⟩ := h
    simp only [Construction.simOut, hrun, Option.map_some, Option.mem_def, Option.some.injEq] at ho
    subst ho
    exact c.wins_simTree H k chal (ι r₀) s a g w hrun hE

/-- Step 3 on a generated key (`ForgerBoundOnKeygen`). -/
theorem step3_onKeygen [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (α : ℝ≥0∞) (hα : ForgerBoundOnKeygen c α) (H : X → V) (k : K) (hk : GeneratedKey c H k)
    (a : Tree X V M R W G) (Qc : Nat) (ha : a.Within Qc) (r : Option (R × G × W))
    (hr : ∀ ρ g w, r = some (ρ, g, w) → c.search H k w = some g) :
    Pr{let chal ← $ᵗ (M × R → W)}[c.varWin H chal k a r] ≤ (Qc + 1) * α := by
  rcases r with _ | ⟨ρ, g₀, w₀⟩
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun chal h => ?_) zero_le
    unfold Construction.varWin at h
    cases hp : a.run H chal with
    | output m ρ g => simp [hp] at h
    | request m next =>
      simp only [hp, Construction.released] at h
      rw [c.base.mall_empty] at h
      exact h.2.2.2
  · let bad (l : M × R) (chal : M × R → W) : Prop :=
      ∃ g, c.check (c.base.pk k) (chal l) g = true ∧
        c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full g₀)
    have hbad (l : M × R) (chal : M × R → W) :
        Pr{let u ← $ᵗ W}[bad l (Function.update chal l u)] ≤ α := by
      simpa only [bad, Function.update_self] using hα H k hk g₀ ⟨w₀, hr ρ g₀ w₀ rfl⟩
    have upper := prEvent_tableQueryLog_bad_le (R := fun _ : M × R => W)
      (program H (some (ρ, g₀, w₀)) a) (Qc+1) (program_budget H _ a Qc ha) bad α hbad
    refine le_trans ?_ (by simpa only [Nat.cast_add, Nat.cast_one] using upper)
    apply prEvent_mono
    intro chal h
    unfold Construction.varWin at h
    cases hp : a.run H chal with
    | output m ρ g => simp [hp] at h
    | request m next =>
      simp only [hp] at h
      exact ⟨_, program_log H _ a chal m next hp, _, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Fixed-`(H, k, a)` bound for `fresh` embedded via `ι : R₀ ↪ R`. -/
theorem fixed_bound_via [Fintype M] [Fintype R] [Fintype R₀]
    [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R₀]
    (c : Construction X V K P N S_sig t W G) (ι : R₀ ↪ R)
    (sim : Simulator X V P N S_sig t G W) (α Γ : ℝ≥0∞)
    (hα : ForgerBoundOnKeygen c α) (hΓ : SimulatableOnKeygen c sim Γ)
    (T Qc : Nat) (H : X → V) (k : K) (hk : GeneratedKey c H k)
    (a : Tree X V M R W G) (ha : a.Within Qc) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R₀)}[
      c.wins H chal k (fun j => ι (ρs j)) a] ≤
      Γ * Pr{let chal ← $ᵗ (M × R → W); let r₀ ← $ᵗ R₀; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal (ι r₀) s a)] +
      Pr{let chal ← $ᵗ (M × R → W)}[Malleable.wins c.base H k (c.botTree chal a)] +
      (saltError Qc T (Fintype.card R₀) + (Qc + 1) * α) := by
  let r (ρs : Fin T → R₀) (ws : Fin T → W) : Option (R × G × W) :=
    c.rounds H k (List.ofFn fun j => (ι (ρs j), ws j))
  have h3 :
      Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R₀); let ws ← $ᵗ (Fin T → W)}[
        c.varWin H chal k a (r ρs ws)] ≤ (Qc + 1) * α := by
    rw [pr_rotate ($ᵗ (M × R → W)) ($ᵗ (Fin T → R₀)) ($ᵗ (Fin T → W))
      fun chal ρs ws => c.varWin H chal k a (r ρs ws)]
    exact prEvent_bind_le' _ _ _ fun ρs _ => prEvent_bind_le' _ _ _ fun ws _ =>
      step3_onKeygen c α hα H k hk a Qc ha (r ρs ws) fun ρ g w h => c.rounds_search H k _ ρ g w h
  have h2 :
      Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R₀); let ws ← $ᵗ (Fin T → W)}[
        c.badH H chal k a (r ρs ws)] ≤
      Γ * Pr{let chal ← $ᵗ (M × R → W); let r₀ ← $ᵗ R₀; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal (ι r₀) s a)] +
      Pr{let chal ← $ᵗ (M × R → W)}[Malleable.wins c.base H k (c.botTree chal a)] := by
    have hb : Function.Bijective (Function.uncurry fun (ρs : Fin T → R₀) (ws : Fin T → W) =>
        (fun j => (ρs j, ws j) : Fin T → R₀ × W)) :=
      ⟨fun x y h => Prod.ext (funext fun j => (Prod.mk.inj (congrFun h j)).1)
        (funext fun j => (Prod.mk.inj (congrFun h j)).2),
       fun rs => ⟨(fun j => (rs j).1, fun j => (rs j).2), rfl⟩⟩
    have key := prEvent_bind_le_combo ($ᵗ (M × R → W))
      (fun chal => do
        let ρs ← $ᵗ (Fin T → R₀)
        let ws ← $ᵗ (Fin T → W)
        pure (c.badH H chal k a (r ρs ws)))
      (fun chal => do
        let r₀ ← $ᵗ R₀
        let s ← sim (c.base.pk k)
        pure (Malleable.wins c.base H k (c.simTree chal (ι r₀) s a)))
      (fun chal => pure (Malleable.wins c.base H k (c.botTree chal a))) Γ 0
      (fun chal _ => by
        have h := step2_via c ι sim Γ hΓ H k hk a chal T
        rw [← SampleableType.prEvent_uniformSample_pair_of_bijective hb
          (fun rs => c.badH H chal k a
            (c.rounds H k (List.ofFn fun j => (ι (rs j).1, (rs j).2))))] at h
        simpa only [prEvent_norm, add_zero] using h)
    simpa only [prEvent_norm, add_zero] using key
  calc
    _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R₀); let ws ← $ᵗ (Fin T → W)}[
          c.idealWin H chal k a (r ρs ws)] +
        saltError Qc T (Fintype.card R₀) := step1_via c ι H k a T Qc ha
    _ ≤ (Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R₀); let ws ← $ᵗ (Fin T → W)}[
          c.badH H chal k a (r ρs ws)] +
        Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R₀); let ws ← $ᵗ (Fin T → W)}[
          c.varWin H chal k a (r ρs ws)]) +
        saltError Qc T (Fintype.card R₀) := by
      gcongr
      have h := prEvent_or_le
        (do
          let chal ← $ᵗ (M × R → W)
          let ρs ← $ᵗ (Fin T → R₀)
          let ws ← $ᵗ (Fin T → W)
          pure (chal, ρs, ws) : ProbComp _)
        (fun z => c.badH H z.1 k a (r z.2.1 z.2.2))
        (fun z => c.varWin H z.1 k a (r z.2.1 z.2.2))
      refine le_trans ?_ (by simpa only [prEvent_norm] using h)
      exact prEvent_bind_mono' _ _ _ fun chal _ => prEvent_bind_mono' _ _ _ fun ρs _ =>
        prEvent_mono _ _ _ fun ws hw => c.idealWin_cover H chal k a _ hw
    _ ≤ (Γ * Pr{let chal ← $ᵗ (M × R → W); let r₀ ← $ᵗ R₀; let s ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (c.simTree chal (ι r₀) s a)] +
        Pr{let chal ← $ᵗ (M × R → W)}[Malleable.wins c.base H k (c.botTree chal a)] +
        (Qc + 1) * α) + saltError Qc T (Fintype.card R₀) := by
      gcongr
    _ = _ := by ring

end EmbeddedFresh

/-! ## Frozen W1 Theorems in `Fresh.lean` -/

/-- Unforgeability of `fresh` embedded via `ι : R₀ ↪ R` inside the common verifier game. -/
theorem fresh_embedded_bound
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype R] [Fintype R₀]
    [DecidableEq M] [DecidableEq R] [DecidableEq R₀]
    [SampleableType W] [SampleableType R₀]
    (c : Construction X V K P N S_sig t W G)
    (ι : R₀ ↪ R) (sim : Simulator X V P N S_sig t G W) (α Γ : ℝ≥0∞)
    (T Qc : Nat) (adv : Adversary X V P M R W G) :
    FreshEmbeddedBoundStmt c ι sim α Γ T Qc adv := by
  intro hα hΓ hadv
  have hpoint (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G) :
      prEvent (winProbWith c changedMessageRule (freshSignerVia c ι T) H chal k a) =
        Pr{let ρs ← $ᵗ (Fin T → R₀)}[c.wins H chal k (fun j => ι (ρs j)) a] := by
    unfold winProbWith Construction.wins
    cases hp : a.run H chal with
    | output m ρ g =>
      simpa only [prEvent_norm] using
        (OracleComp.prEvent_bind_const ($ᵗ (Fin T → R₀) : ProbComp (Fin T → R₀))
          (pure (c.verify H chal (c.base.pk k) m ρ g = true))).symm
    | request m next =>
      simp only [freshSignerVia, changedMessageRule, prEvent_norm]
  have hreal : advWith c changedMessageRule (freshSignerVia c ι T) adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      let ρs ← $ᵗ (Fin T → R₀)
      pure (c.wins H chal k (fun j => ι (ρs j)) a)) := by
    unfold advWith
    have h1 : prEvent (do
        let H ← $ᵗ (X → V)
        let chal ← $ᵗ (M × R → W)
        let k ← c.base.keygen H
        let a ← adv (c.base.pk k)
        winProbWith c changedMessageRule (freshSignerVia c ι T) H chal k a) =
      prEvent (do
        let H ← $ᵗ (X → V)
        let chal ← $ᵗ (M × R → W)
        let k ← c.base.keygen H
        let a ← adv (c.base.pk k)
        let ρs ← $ᵗ (Fin T → R₀)
        pure (c.wins H chal k (fun j => ι (ρs j)) a)) :=
      prEvent_bind_congr' _ _ _ fun H =>
      prEvent_bind_congr' _ _ _ fun chal =>
      prEvent_bind_congr' _ _ _ fun k =>
      prEvent_bind_congr' _ _ _ fun a => by simpa only [prEvent_norm] using hpoint H chal k a
    rw [h1]
    refine prEvent_bind_congr' _ _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × R → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => (fun ρs => c.wins H chal ka.1 (fun j => ι (ρs j)) ka.2) <$> ($ᵗ (Fin T → R₀)))
    simpa only [prEvent_norm] using h
  have hsim : Malleable.advantage c.base (simReductionVia c ι sim adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      let r₀ ← $ᵗ R₀
      let s ← sim (c.base.pk k)
      pure (Malleable.wins c.base H k (c.simTree chal (ι r₀) s a))) := by
    simp only [Malleable.advantage, Malleable.experiment, simReductionVia, prEvent_norm]
  have hbot : Malleable.advantage c.base (c.botReduction adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      pure (Malleable.wins c.base H k (c.botTree chal a))) := by
    simp only [Malleable.advantage, Malleable.experiment, Construction.botReduction, prEvent_norm]
  rw [hreal, hsim, hbot, add_assoc]
  refine prEvent_bind_le_combo _ _ _ _ _ _ fun H _ => ?_
  refine prEvent_bind_le_combo _ _ _ _ _ _ fun k hk => ?_
  refine prEvent_bind_le_combo _ _ _ _ _ _ fun a ha => ?_
  have h := fixed_bound_via c ι sim α Γ hα hΓ T Qc H k hk a (hadv _ a ha)
  simpa only [prEvent_norm] using h

/-- Hash-query resource bounds for `simReductionVia` (`≤ Qh + Qs`) and `botReduction` (`≤ Qh`). -/
theorem fresh_embedded_queries
    [Fintype M] [Fintype R] [Fintype R₀]
    [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R₀]
    (c : Construction X V K P N S_sig t W G)
    (ι : R₀ ↪ R) (sim : Simulator X V P N S_sig t G W)
    (adv : Adversary X V P M R W G) (Qh Qs : Nat) :
    FreshEmbeddedQueriesStmt c ι sim adv Qh Qs := by
  intro hadv hsim
  refine ⟨?_, c.botReduction_within adv Qh hadv⟩
  intro p b hb
  simp only [simReductionVia, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨a, ha, chal, -, r₀, -, s, hs, rfl⟩ := hb
  exact c.simTree_within chal (ι r₀) s a Qh Qs (hadv p a ha) (hsim p s hs)

end Introspection.Script.TwoLevel
