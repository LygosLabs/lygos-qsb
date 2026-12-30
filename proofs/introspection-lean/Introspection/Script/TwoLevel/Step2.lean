import Introspection.Script.TwoLevel.Interface
import Introspection.Script.TwoLevel.Ratio
import Introspection.Script.Step2

/-! Workstream W2: Step 2 joint-row domination, `E`-epoch induction, `swapSlice` involution,
    and the Step 2 bounds for standard two-level signing and winner-mask leakage. -/
namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script MeasureTheory
open scoped ENNReal

section Helpers

variable {X V K P N S_sig M S L W G α : Type} {t : Nat}

/-- Tail schedule obtained by dropping epoch `0` from an `(E + 1)`-epoch schedule. -/
def EpochSchedule.tail {E : Nat} (sched : EpochSchedule L (E + 1)) : EpochSchedule L E where
  size e := sched.size e.succ
  index e := sched.index e.succ

/-- Characterization of a successful `evalEpochList` call. -/
theorem evalEpochList_eq_some (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} (idx : Fin b ↪ L)
    (H : X → V) (k : K) (μ : L) (row : L → W)
    {j : Fin b} {lt : L} {g : G} {w : W}
    (h : evalEpochList c act idx H k μ row = some (j, lt, g, w)) :
    lt = act (idx j) μ ∧
    w = row lt ∧
    c.search H k w = some g ∧
    ∀ i : Fin b, i < j → c.search H k (row (act (idx i) μ)) = none := by
  unfold evalEpochList at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, j', l₂, hsplit, hsome, hnone⟩ := h
  cases hs : c.search H k (row (act (idx j') μ)) with
  | none => simp [hs] at hsome
  | some g' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsome
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hsome
    refine ⟨rfl, rfl, hs, fun i hi => ?_⟩
    have hlen_fr : l₁.length + 1 + l₂.length = b := by
      have := congrArg List.length hsplit
      simp only [List.length_finRange, List.length_append, List.length_cons] at this
      omega
    have hi_mem : i ∈ l₁ := by
      have hlen : l₁.length = j'.val := by
        have hlt_fr : l₁.length < (List.finRange b).length := by
          rw [List.length_finRange]; omega
        have hget : (List.finRange b)[l₁.length]'hlt_fr = j' := by
          simp [hsplit]
        simpa [List.getElem_finRange] using congrArg Fin.val hget
      have hlt : i.val < l₁.length := by omega
      have hi_lt_fr : i.val < (List.finRange b).length := by
        rw [List.length_finRange]; exact i.isLt
      have hget : (List.finRange b)[i.val]'hi_lt_fr = l₁[i.val] := by
        simp [hsplit, List.getElem_append_left hlt]
      rw [List.getElem_finRange] at hget
      have : i = l₁[i.val] := Fin.ext (by simpa using congrArg Fin.val hget)
      rw [this]
      exact List.getElem_mem hlt
    have hni := hnone i hi_mem
    cases hsi : c.search H k (row (act (idx i) μ)) with
    | none => rfl
    | some g'' => simp [hsi] at hni

/-- `evalEpochList` returns `none` iff every rank in the epoch fails `c.search`. -/
theorem step2_evalEpochList_eq_none_iff (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} (idx : Fin b ↪ L)
    (H : X → V) (k : K) (μ : L) (row : L → W) :
    evalEpochList c act idx H k μ row = none ↔
      ∀ j : Fin b, ¬ (c.search H k (row (act (idx j) μ))).isSome := by
  unfold evalEpochList
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h j
    have hj := h j (List.mem_finRange j)
    cases hs : c.search H k (row (act (idx j) μ)) with
    | none => simp
    | some g => simp [hs] at hj
  · intro h j _
    have hj := h j
    cases hs : c.search H k (row (act (idx j) μ)) with
    | none => simp [hs]
    | some g => simp [hs] at hj

/-- Every `idealEpochs` output satisfies `HonestEpochOutcome`. -/
theorem step2_idealEpochs_honest (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (ss : Fin E → S) (μs : Fin E → L) (rows : Fin E → L → W) :
    HonestEpochOutcome c act sched H k (idealEpochs c act sched H k ss μs rows) := by
  cases hr : idealEpochs c act sched H k ss μs rows with
  | none => trivial
  | some w =>
    unfold idealEpochs at hr
    rw [List.findSome?_eq_some_iff] at hr
    obtain ⟨_, e, _, _, hsome, _⟩ := hr
    cases he : evalEpochList c act (sched.index e) H k (μs e) (rows e) with
    | none => simp [he] at hsome
    | some x =>
      rcases x with ⟨j, lt, g, ch⟩
      simp only [he, Option.map_some, Option.some.injEq] at hsome
      subst hsome
      exact evalEpochList_eq_some c act (sched.index e) H k (μs e) (rows e) he

/-- Unrolling `idealEpochs` on `Fin.cons` for an `(E + 1)`-epoch schedule. -/
theorem idealEpochs_cons (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L (E + 1))
    (H : X → V) (k : K) (s : S) (ss : Fin E → S) (μ : L) (μs : Fin E → L)
    (row : L → W) (rows : Fin E → L → W) :
    idealEpochs c act sched H k (Fin.cons s ss) (Fin.cons μ μs) (Fin.cons row rows) =
      match evalEpochList c act (sched.index 0) H k μ row with
      | some (j, lt, g, w) =>
        some { epoch := 0, rank := j, salt := s, mask := μ, locktime := lt,
               payload := g, challenge := w, row := row }
      | none =>
        (idealEpochs c act sched.tail H k ss μs rows).map fun w =>
          { epoch := w.epoch.succ, rank := w.rank, salt := w.salt, mask := w.mask,
            locktime := w.locktime, payload := w.payload, challenge := w.challenge, row := w.row } := by
  unfold idealEpochs
  rw [List.finRange_succ, List.findSome?_cons]
  simp only [Fin.cons_zero]
  cases h0 : evalEpochList c act (sched.index 0) H k μ row with
  | some x =>
    rcases x with ⟨j, lt, g, w⟩
    rfl
  | none =>
    simp only [Option.map_none, List.findSome?_map]
    have hcomp : ∀ (l : List (Fin E)),
        l.findSome? (fun e =>
          (evalEpochList c act (sched.index e.succ) H k (μs e) (rows e)).map fun x =>
            ({ epoch := e.succ, rank := x.1, salt := ss e, mask := μs e,
               locktime := x.2.1, payload := x.2.2.1, challenge := x.2.2.2,
               row := rows e } : EpochWin S L W G sched)) =
        (l.findSome? fun e =>
          (evalEpochList c act (sched.tail.index e) H k (μs e) (rows e)).map fun x =>
            ({ epoch := e, rank := x.1, salt := ss e, mask := μs e,
               locktime := x.2.1, payload := x.2.2.1, challenge := x.2.2.2,
               row := rows e } : EpochWin S L W G sched.tail)).map fun w =>
          { epoch := w.epoch.succ, rank := w.rank, salt := w.salt, mask := w.mask,
            locktime := w.locktime, payload := w.payload, challenge := w.challenge, row := w.row } := by
      intro l
      induction l with
      | nil => rfl
      | cons e es ih =>
        simp only [List.findSome?_cons, EpochSchedule.tail]
        cases evalEpochList c act (sched.index e.succ) H k (μs e) (rows e) with
        | none => exact ih
        | some x => rfl
    have hfun :
        ((fun e : Fin (E + 1) =>
            (evalEpochList c act (sched.index e) H k
              ((Fin.cons μ μs : Fin (E + 1) → L) e)
              ((Fin.cons row rows : Fin (E + 1) → L → W) e)).map
              fun x =>
                ({ epoch := e, rank := x.1,
                   salt := (Fin.cons s ss : Fin (E + 1) → S) e,
                   mask := (Fin.cons μ μs : Fin (E + 1) → L) e,
                   locktime := x.2.1, payload := x.2.2.1, challenge := x.2.2.2,
                   row := (Fin.cons row rows : Fin (E + 1) → L → W) e } :
                    EpochWin S L W G sched)) ∘ Fin.succ) =
        (fun e : Fin E =>
          (evalEpochList c act (sched.index e.succ) H k (μs e) (rows e)).map fun x =>
            ({ epoch := e.succ, rank := x.1, salt := ss e, mask := μs e,
               locktime := x.2.1, payload := x.2.2.1, challenge := x.2.2.2,
               row := rows e } : EpochWin S L W G sched)) := by
      funext e
      simp [Fin.cons_succ]
    rw [hfun]
    exact hcomp (List.finRange E)

/-- Helper: `prEvent_bind_le_combo2` quantified over all elements. -/
theorem prEvent_bind_le_combo2_all {m : Type → Type} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {β : Type} (mx : m β)
    (f g₁ g₂ g₃ : β → m Prop) (Γ : ℝ≥0∞)
    (h : ∀ a, prEvent (f a) ≤ Γ * (prEvent (g₁ a) + prEvent (g₂ a)) + prEvent (g₃ a)) :
    prEvent (mx >>= f) ≤
      Γ * (prEvent (mx >>= g₁) + prEvent (mx >>= g₂)) + prEvent (mx >>= g₃) := by
  let : MeasurableSpace β := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  calc
    _ ≤ ∫⁻ a, (Γ * (prEvent (g₁ a) + prEvent (g₂ a)) + prEvent (g₃ a)) ∂𝒟[mx] :=
      lintegral_mono h
    _ = Γ * (∫⁻ a, prEvent (g₁ a) ∂𝒟[mx] + ∫⁻ a, prEvent (g₂ a) ∂𝒟[mx]) +
        ∫⁻ a, prEvent (g₃ a) ∂𝒟[mx] := by
      rw [lintegral_add_right _ Measurable.of_discrete,
        lintegral_const_mul _ Measurable.of_discrete,
        lintegral_add_right _ Measurable.of_discrete]

/-- A bound of the form `Γ * (p₁ + p₂) + p₃` on every continuation in the support
    survives a common draw. -/
theorem prEvent_bind_le_combo2 {β : Type} (mx : ProbComp β)
    (f g₁ g₂ g₃ : β → ProbComp Prop) (Γ : ℝ≥0∞)
    (h : ∀ a ∈ support mx,
      prEvent (f a) ≤ Γ * (prEvent (g₁ a) + prEvent (g₂ a)) + prEvent (g₃ a)) :
    prEvent (mx >>= f) ≤
      Γ * (prEvent (mx >>= g₁) + prEvent (mx >>= g₂)) + prEvent (mx >>= g₃) := by
  rw [bind_eq_attach_bind mx f, bind_eq_attach_bind mx g₁,
    bind_eq_attach_bind mx g₂, bind_eq_attach_bind mx g₃]
  exact prEvent_bind_le_combo2_all _ _ _ _ _ _ fun a => h a.1 a.2

/-- Splitting a uniform `(Fin (n + 1) → α)` draw inside a continuation. -/
theorem prEvent_bind_finCons {β : Type} [SampleableType β] {n : ℕ}
    (f : (Fin (n + 1) → β) → ProbComp Prop) :
    prEvent (($ᵗ (Fin (n + 1) → β) : ProbComp _) >>= f) =
      prEvent (do let x ← $ᵗ β; let w ← $ᵗ (Fin n → β); f (Fin.cons x w)) := by
  have hbij : Function.Bijective
      (Function.uncurry fun (x : β) (w : Fin n → β) => (Fin.cons x w : Fin (n + 1) → β)) := by
    refine ⟨fun a b hab => ?_, fun v => ⟨(v 0, Fin.tail v), Fin.cons_self_tail v⟩⟩
    obtain ⟨x₁, w₁⟩ := a
    obtain ⟨x₂, w₂⟩ := b
    simp only [Function.uncurry_apply_pair] at hab
    have hx : x₁ = x₂ := by simpa using congrFun hab 0
    have hw : w₁ = w₂ := by simpa using congrArg Fin.tail hab
    rw [hx, hw]
  have heq : (do let x ← $ᵗ β; let w ← $ᵗ (Fin n → β); pure (Fin.cons x w : Fin (n + 1) → β)) =ᵈ
      ($ᵗ (Fin (n + 1) → β) : ProbComp _) :=
    SampleableType.evalDistEq_uniformSample_pair_of_bijective hbij
  have hbind := heq.bind_left f
  simpa only [bind_assoc, pure_bind, id_map] using (hbind.prEvent_eq id).symm

/-- Probability that all `b` distinct cells `f 0, ..., f (b-1)` of a uniform table satisfy `P`
    is `(Pr[P])^b`. -/
theorem prEvent_uniformTable_forall_fin [Fintype L] [DecidableEq L] [SampleableType W]
    {b : Nat} (f : Fin b ↪ L) (P : W → Prop) :
    Pr{let row ← $ᵗ (L → W)}[∀ j : Fin b, P (row (f j))] =
      (Pr{let w ← $ᵗ W}[P w]) ^ b := by
  induction b with
  | zero =>
    simp
  | succ b ih =>
    let f' : Fin b ↪ L := (Fin.succEmb b).trans f
    rw [prEvent_uniformTable_update (R := fun _ : L => W) (f 0)]
    have hiff : ∀ (w : W) (row : L → W),
        (∀ j : Fin (b + 1), P (Function.update row (f 0) w (f j))) ↔
          (P w ∧ ∀ j : Fin b, P (row (f' j))) := by
      intro w row
      rw [Fin.forall_fin_succ]
      simp only [Function.update_self, f', Function.Embedding.trans_apply, Fin.succEmb]
      refine and_congr_right fun _ => forall_congr' fun j => ?_
      have hne : f j.succ ≠ f 0 := fun heq => Fin.succ_ne_zero j (f.injective heq)
      simp only [Function.Embedding.coeFn_mk, Function.update_of_ne hne]
    simp only [hiff]
    rw [prEvent_bind_bind_and, ih f', pow_succ']

/-- Failure probability of a single ideal epoch of width `b` is `(1 - p)^b`. -/
theorem prEvent_evalEpochList_none [Fintype L] [DecidableEq L]
    [SampleableType L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (hact : IsMaskAction act) {b : Nat} (idx : Fin b ↪ L)
    (H : X → V) (k : K) :
    Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[evalEpochList c act idx H k μ row = none] =
      (1 - successProb c H k) ^ b := by
  have hnot : Pr{let w ← $ᵗ W}[¬ (c.search H k w).isSome] = 1 - successProb c H k := by
    have hsum : successProb c H k + Pr{let w ← $ᵗ W}[¬ (c.search H k w).isSome] = 1 := by
      unfold successProb
      rw [prEvent_add_prEvent_not_eq_prEvent_true]
      simp
    have hne : successProb c H k ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
    rw [← hsum, ENNReal.add_sub_cancel_left hne]
  have hfixed : ∀ μ : L,
      Pr{let row ← $ᵗ (L → W)}[evalEpochList c act idx H k μ row = none] =
        (1 - successProb c H k) ^ b := by
    intro μ
    let f : Fin b ↪ L := idx.trans ⟨fun l => act l μ, (hact.2 μ).injective⟩
    have heq : ∀ row : L → W,
        (evalEpochList c act idx H k μ row = none) ↔
          (∀ j : Fin b, ¬ (c.search H k (row (f j))).isSome) :=
      fun row => step2_evalEpochList_eq_none_iff c act idx H k μ row
    simp only [heq]
    rw [prEvent_uniformTable_forall_fin f (fun w => ¬ (c.search H k w).isSome), hnot]
  let : MeasurableSpace L := ⊤
  rw [prEvent_bind_of_discrete]
  simp_rw [hfixed]
  rw [lintegral_const]
  simp

/-- Generic slice-swapping involution on `(chal, row)` for any strategy `a` whose leaf move
    identifies an optional requested message `reqMsg : α → Option M`. -/
def swapSliceGen [DecidableEq M] [DecidableEq S]
    (reqMsg : α → Option M) (H : X → V) (a : Strategy X V (M × (S × L)) W α) (s : S)
    (p : (M × (S × L) → W) × (L → W)) : (M × (S × L) → W) × (L → W) :=
  let (chal, row) := p
  match reqMsg (a.run H chal) with
  | none => (chal, row)
  | some m =>
    if ∀ l ∈ a.labels H chal, l.1 = m → l.2.1 ≠ s then
      (fun l => if l.1 = m ∧ l.2.1 = s then row l.2.2 else chal l,
       fun lt => chal (m, (s, lt)))
    else (chal, row)

theorem swapSliceGen_involutive [DecidableEq M] [DecidableEq S]
    (reqMsg : α → Option M) (H : X → V) (a : Strategy X V (M × (S × L)) W α) (s : S) :
    Function.Involutive (swapSliceGen reqMsg H a s) := by
  rintro ⟨chal, row⟩
  have hinner : ∀ (c₁ : M × (S × L) → W) (r₁ : L → W),
      swapSliceGen reqMsg H a s (c₁, r₁) =
        match reqMsg (a.run H c₁) with
        | none => (c₁, r₁)
        | some m =>
          if ∀ l ∈ a.labels H c₁, l.1 = m → l.2.1 ≠ s then
            (fun l => if l.1 = m ∧ l.2.1 = s then r₁ l.2.2 else c₁ l,
             fun lt => c₁ (m, (s, lt)))
          else (c₁, r₁) := fun _ _ => rfl
  rw [hinner chal row]
  cases hr : reqMsg (a.run H chal) with
  | none =>
    dsimp only
    rw [hinner chal row, hr]
  | some m =>
    dsimp only
    by_cases hf : ∀ l ∈ a.labels H chal, l.1 = m → l.2.1 ≠ s
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
      set chal' : M × (S × L) → W := fun l => if l.1 = m ∧ l.2.1 = s then row l.2.2 else chal l
      have hcongr := Strategy.run_congr H chal chal' a fun l hl => by
        have hne : ¬ (l.1 = m ∧ l.2.1 = s) := fun ⟨h1, h2⟩ => hf l hl h1 h2
        simp [chal', hne]
      have hr' : reqMsg (a.run H chal') = some m := by rw [hcongr.1, hr]
      have hf' : ∀ l ∈ a.labels H chal', l.1 = m → l.2.1 ≠ s := by
        rw [hcongr.2]; exact hf
      rw [hinner chal' _, hr']
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hf')]
      refine Prod.ext ?_ ?_
      · funext l
        by_cases hl : l.1 = m ∧ l.2.1 = s
        · rcases l with ⟨m', s', lt'⟩
          simp only at hl
          rcases hl with ⟨rfl, rfl⟩
          simp
        · simp [chal', hl]
      · funext lt
        simp [chal']
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hf), hinner chal row, hr]
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]

theorem swapSliceGen_bijective [DecidableEq M] [DecidableEq S]
    (reqMsg : α → Option M) (H : X → V) (a : Strategy X V (M × (S × L)) W α) (s : S) :
    Function.Bijective (swapSliceGen reqMsg H a s) :=
  (swapSliceGen_involutive reqMsg H a s).bijective

/-- Key patching equality for `swapSliceGen`: when the strategy requests `m` with fresh salt `s`,
    the whole-row patch of `(chal, Function.update row lt w)` equals the single-cell update
    `Function.update chal' (m, (s, lt)) w`. -/
theorem patch_update_eq_update_swap [DecidableEq M] [DecidableEq S] [DecidableEq L]
    (chal : M × (S × L) → W) (row : L → W) (m : M) (s : S) (lt : L) (w : W) :
    (fun l : M × (S × L) =>
      if l.1 = m ∧ l.2.1 = s then Function.update row lt w l.2.2 else chal l) =
    Function.update
      (fun l : M × (S × L) => if l.1 = m ∧ l.2.1 = s then row l.2.2 else chal l)
      (m, (s, lt)) w := by
  funext l
  by_cases h : l = (m, (s, lt))
  · subst h; simp
  · rw [Function.update_of_ne h]
    by_cases hms : l.1 = m ∧ l.2.1 = s
    · have hlt : l.2.2 ≠ lt := by
        intro heq
        apply h
        rcases l with ⟨m', s', lt'⟩
        simp only at hms heq
        rcases hms with ⟨rfl, rfl⟩
        rw [heq]
      simp [hms, Function.update_of_ne hlt]
    · simp [hms]

/-- `simTreeMask` wins the base game when the simulated reply leads to `badHMask`. -/
theorem wins_simTreeMask [DecidableEq M] [DecidableEq S] [DecidableEq L]
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (k : K) (chal : M × (S × L) → W) (s : S) (lt μ : L)
    (simT : SimTree X V N S_sig t (G × W)) (a : MaskTree X V M S L W G) (g : G) (w : W)
    (hs : simT.run c.base H k Requests.empty = some ((g, w), c.full g))
    (h : match a.run H chal with
      | .output _ _ g' => c.base.verify H (c.base.pk k) (c.baseOf g').1 (c.baseOf g').2 = true
      | .request m next =>
        let out := (next (some (((s, lt), g), μ))).run H (Function.update chal (m, (s, lt)) w)
        c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
          c.baseOf out.2.2 ∉ c.base.mall H (c.base.pk k) (c.full g)) :
    Malleable.wins c.base H k (simTreeMask c chal s lt μ simT a) := by
  unfold Malleable.wins simTreeMask
  rw [Strategy.run_toBase]
  cases hp : a.run H chal with
  | output m ρ' g' =>
    simp only [hp] at h
    exact ⟨_, _, _, rfl, h, by rw [c.base.mall_empty]; exact Set.notMem_empty _⟩
  | request m next =>
    simp only [hp] at h
    simp only [SimTree.run_toBase, hs, Option.bind_some, Strategy.run_toBase]
    exact ⟨_, _, _, rfl, h.1, h.2⟩

/-- `botTreeMask` wins the base game when the reply `none` leads to `badHMask`. -/
theorem wins_botTreeMask [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (k : K) (chal : M × (S × L) → W) (a : MaskTree X V M S L W G)
    {E : Nat} {sched : EpochSchedule L E}
    (h : badHMask c (sched := sched) H chal k a none) :
    Malleable.wins c.base H k (botTreeMask c chal a) := by
  unfold badHMask at h
  unfold Malleable.wins botTreeMask
  rw [Strategy.run_toBase]
  cases hp : a.run H chal with
  | output m ρ' g' =>
    simp only [hp] at h
    exact ⟨_, _, _, rfl, h, by rw [c.base.mall_empty]; exact Set.notMem_empty _⟩
  | request m next =>
    simp only [hp, EpochWin.pubWithMask, patchEpoch, releasedEpoch, Option.map_none] at h
    simp only [Strategy.run_toBase]
    exact ⟨_, _, _, rfl, h.1, h.2⟩

end Helpers

section EpochDomination

variable {X V K P N S_sig M S L W G : Type} {t : Nat}

/-- **Workstream W2**: Single-epoch joint-row domination (`EpochJointDominatedStmt`). -/
theorem epochJointDominated
    [Fintype S] [Fintype L] [DecidableEq L]
    [SampleableType S] [SampleableType L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} (idx : Fin b ↪ L)
    (sim : Simulator X V P N S_sig t G W) (Γ C : ℝ≥0∞)
    (H : X → V) (k : K) (Event : S × L × G × (L → W) → Prop) :
    EpochJointDominatedStmt c act idx sim Γ C H k Event := by
  intro hact hk hΓ hratio
  set p := successProb c H k with hp_def
  set Pcomp : S → ℝ≥0∞ := fun s =>
    Pr{let lt ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)}[
      ∃ o ∈ c.simOut H k simT, Event (s, lt, o.1, Function.update row lt o.2)]
  have hfixed : ∀ s : S,
      Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
        ∃ j lt g w, evalEpochList c act idx H k μ row = some (j, lt, g, w) ∧
          Event (s, lt, g, row)] ≤
        C * (1 - (1 - p) ^ b) * Γ * Pcomp s := by
    intro s
    have hdrop :
        Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
          ∃ j lt g w, evalEpochList c act idx H k μ row = some (j, lt, g, w) ∧
            Event (s, lt, g, row)] ≤
        Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
          ∃ j : Fin b, ∃ g, c.search H k (row (act (idx j) μ)) = some g ∧
            Event (s, act (idx j) μ, g, row)] := by
      refine prEvent_bind_mono' _ _ _ fun μ _ => prEvent_mono _ _ _ fun row h => ?_
      obtain ⟨j, lt, g, w, heval, hEv⟩ := h
      obtain ⟨rfl, rfl, hsearch, _⟩ := evalEpochList_eq_some c act idx H k μ row heval
      exact ⟨j, g, hsearch, hEv⟩
    have hunion :
        Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
          ∃ j : Fin b, ∃ g, c.search H k (row (act (idx j) μ)) = some g ∧
            Event (s, act (idx j) μ, g, row)] ≤
        ∑ j : Fin b, Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
          ∃ g, c.search H k (row (act (idx j) μ)) = some g ∧
            Event (s, act (idx j) μ, g, row)] := by
      have h := prEvent_exists_le
        (do let μ ← $ᵗ L; let row ← $ᵗ (L → W); pure (μ, row) : ProbComp _)
        (fun (j : Fin b) (z : L × (L → W)) =>
          ∃ g, c.search H k (z.2 (act (idx j) z.1)) = some g ∧
            Event (s, act (idx j) z.1, g, z.2))
      simpa only [prEvent_norm] using h
    have hj_bound : ∀ j : Fin b,
        Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
          ∃ g, c.search H k (row (act (idx j) μ)) = some g ∧
            Event (s, act (idx j) μ, g, row)] ≤
        Γ * p * Pcomp s := by
      intro j
      have hbij : Function.Bijective (fun z : L × (L → W) => (act (idx j) z.1, z.2)) := by
        constructor
        · rintro ⟨μ₁, r₁⟩ ⟨μ₂, r₂⟩ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext ((hact.1 (idx j)).injective h.1) h.2
        · rintro ⟨lt, r⟩
          obtain ⟨μ, hμ⟩ := (hact.1 (idx j)).surjective lt
          exact ⟨(μ, r), Prod.ext hμ rfl⟩
      have hreindex :
          Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
            ∃ g, c.search H k (row (act (idx j) μ)) = some g ∧
              Event (s, act (idx j) μ, g, row)] =
          Pr{let lt ← $ᵗ L; let row ← $ᵗ (L → W)}[
            ∃ g, c.search H k (row lt) = some g ∧ Event (s, lt, g, row)] := by
        rw [← SampleableType.prEvent_uniformSample_prod
            (p := fun z : L × (L → W) =>
              ∃ g, c.search H k (z.2 (act (idx j) z.1)) = some g ∧
                Event (s, act (idx j) z.1, g, z.2)),
          ← SampleableType.prEvent_uniformSample_prod
            (p := fun z : L × (L → W) =>
              ∃ g, c.search H k (z.2 z.1) = some g ∧ Event (s, z.1, g, z.2))]
        exact SampleableType.prEvent_uniformSample_comp_of_bijective hbij
          (fun z : L × (L → W) => ∃ g, c.search H k (z.2 z.1) = some g ∧ Event (s, z.1, g, z.2))
      rw [hreindex]
      refine prEvent_bind_le_const_mul ($ᵗ L) _ _ (Γ * p) fun lt _ => ?_
      rw [prEvent_uniformTable_update (R := fun _ : L => W) lt,
        pr_swap ($ᵗ W) ($ᵗ (L → W))]
      simp only [Function.update_self]
      refine prEvent_bind_le_const_mul ($ᵗ (L → W)) _ _ (Γ * p) fun row _ => ?_
      exact hΓ.dominates H k hk {o | Event (s, lt, o.1, Function.update row lt o.2)}
    calc
      _ ≤ ∑ j : Fin b, Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
            ∃ g, c.search H k (row (act (idx j) μ)) = some g ∧
              Event (s, act (idx j) μ, g, row)] := hdrop.trans hunion
      _ ≤ ∑ _j : Fin b, (Γ * p * Pcomp s) := Finset.sum_le_sum fun j _ => hj_bound j
      _ = ((b : ℝ≥0∞) * p) * Γ * Pcomp s := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (C * (1 - (1 - p) ^ b)) * Γ * Pcomp s :=
          mul_le_mul' (mul_le_mul' hratio le_rfl) le_rfl
  exact prEvent_bind_le_const_mul ($ᵗ S) _ _ (C * (1 - (1 - p) ^ b) * Γ) fun s _ => hfixed s

/-- **Workstream W2**: `E`-epoch induction (`EpochRoundsDominatedStmt`). -/
theorem epochRoundsDominated
    [Fintype S] [Fintype L] [DecidableEq L]
    [SampleableType S] [SampleableType L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (Γ C : ℝ≥0∞)
    (H : X → V) (k : K) (Event : Option (S × L × G × (L → W)) → Prop) (ι : ℝ≥0∞) :
    EpochRoundsDominatedStmt c act sched B sim Γ C H k Event ι := by
  intro hact hsize hk hΓ hratio hι
  set p := successProb c H k with hp_def
  set Pcomp := Pr{let s ← $ᵗ S; let lt ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)}[
    ∃ o ∈ c.simOut H k simT, Event (some (s, lt, o.1, Function.update row lt o.2))] with hPcomp
  induction E with
  | zero =>
    by_cases hE : Event none
    · exact (prEvent_le_one _).trans ((hι hE).trans le_add_self)
    · refine le_trans ?_ zero_le
      refine prEvent_bind_le' ($ᵗ (Fin 0 → S)) _ 0 fun ss _ =>
        prEvent_bind_le' ($ᵗ (Fin 0 → L)) _ 0 fun μs _ =>
          (prEvent_eq_zero_of_forall_not _ _ fun rows h => hE (by simpa [idealEpochs] using h)).le
  | succ E ih =>
    set b₀ := sched.size 0
    have hb₀_le : b₀ ≤ B := hsize 0
    have hratio₀ : ratioOKENN b₀ p C :=
      epochRatioBound_mono_width c b₀ B C hb₀_le hratio H k hk
    have htail_size : ∀ e : Fin E, sched.tail.size e ≤ B := fun e => hsize e.succ
    let headEv (z : S × L × (L → W)) : Prop :=
      ∃ j lt g w, evalEpochList c act (sched.index 0) H k z.2.1 z.2.2 = some (j, lt, g, w) ∧
        Event (some (z.1, lt, g, z.2.2))
    let failEv (z : S × L × (L → W)) : Prop :=
      evalEpochList c act (sched.index 0) H k z.2.1 z.2.2 = none
    let tailEv (t : (Fin E → S) × (Fin E → L) × (Fin E → L → W)) : Prop :=
      Event ((idealEpochs c act sched.tail H k t.1 t.2.1 t.2.2).map fun w =>
        (w.salt, w.locktime, w.payload, w.row))
    let mHead : ProbComp (S × L × (L → W)) := do
      let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W); pure (s, μ, row)
    let mTail : ProbComp ((Fin E → S) × (Fin E → L) × (Fin E → L → W)) := do
      let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
      pure (ss, μs, rows)
    have hsplit :
        Pr{let ss ← $ᵗ (Fin (E + 1) → S); let μs ← $ᵗ (Fin (E + 1) → L)
           let rows ← $ᵗ (Fin (E + 1) → L → W)}[
          Event ((idealEpochs c act sched H k ss μs rows).map fun w =>
            (w.salt, w.locktime, w.payload, w.row))] =
        Pr{let z ← mHead; let t ← mTail}[
          Event ((idealEpochs c act sched H k (Fin.cons z.1 t.1) (Fin.cons z.2.1 t.2.1)
            (Fin.cons z.2.2 t.2.2)).map fun w =>
              (w.salt, w.locktime, w.payload, w.row))] := by
      simp only [mHead, mTail, prEvent_norm]
      rw [prEvent_bind_finCons]
      refine prEvent_bind_congr' ($ᵗ S) _ _ fun s => ?_
      have hstep1 :
          Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin (E + 1) → L)
             let rows ← $ᵗ (Fin (E + 1) → L → W)}[
            Event ((idealEpochs c act sched H k (Fin.cons s ss) μs rows).map
              fun (w : EpochWin S L W G sched) => (w.salt, w.locktime, w.payload, w.row))] =
          Pr{let ss ← $ᵗ (Fin E → S); let μ ← $ᵗ L; let μs ← $ᵗ (Fin E → L)
             let row ← $ᵗ (L → W); let rows ← $ᵗ (Fin E → L → W)}[
            Event ((idealEpochs c act sched H k (Fin.cons s ss) (Fin.cons μ μs)
              (Fin.cons row rows)).map
              fun (w : EpochWin S L W G sched) => (w.salt, w.locktime, w.payload, w.row))] := by
        refine prEvent_bind_congr' ($ᵗ (Fin E → S)) _ _ fun ss => ?_
        rw [prEvent_bind_finCons]
        refine prEvent_bind_congr' ($ᵗ L) _ _ fun μ => ?_
        refine prEvent_bind_congr' ($ᵗ (Fin E → L)) _ _ fun μs => ?_
        simpa only [prEvent_norm] using prEvent_bind_finCons
          (fun (rows : Fin (E + 1) → L → W) =>
            pure (Event ((idealEpochs c act sched H k (Fin.cons s ss) (Fin.cons μ μs) rows).map
              fun (w : EpochWin S L W G sched) => (w.salt, w.locktime, w.payload, w.row))))
      rw [hstep1, prEvent_swap ($ᵗ (Fin E → S)) ($ᵗ L)]
      refine prEvent_bind_congr' ($ᵗ L) _ _ fun μ => ?_
      have hstep2 :
          Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
             let row ← $ᵗ (L → W); let rows ← $ᵗ (Fin E → L → W)}[
            Event ((idealEpochs c act sched H k (Fin.cons s ss) (Fin.cons μ μs)
              (Fin.cons row rows)).map
              fun (w : EpochWin S L W G sched) => (w.salt, w.locktime, w.payload, w.row))] =
          Pr{let ss ← $ᵗ (Fin E → S); let row ← $ᵗ (L → W)
             let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
            Event ((idealEpochs c act sched H k (Fin.cons s ss) (Fin.cons μ μs)
              (Fin.cons row rows)).map
              fun (w : EpochWin S L W G sched) => (w.salt, w.locktime, w.payload, w.row))] :=
        prEvent_bind_congr' ($ᵗ (Fin E → S)) _ _ fun ss =>
          prEvent_swap ($ᵗ (Fin E → L)) ($ᵗ (L → W)) _
      rw [hstep2]
      exact prEvent_swap ($ᵗ (Fin E → S)) ($ᵗ (L → W)) _
    have hhead : Pr{let z ← mHead}[headEv z] ≤ C * (1 - (1 - p) ^ b₀) * Γ * Pcomp := by
      simpa only [mHead, headEv, prEvent_norm, hPcomp, hp_def] using
        epochJointDominated c act (sched.index 0) sim Γ C H k (fun x => Event (some x))
          hact hk hΓ hratio₀
    have hfail : Pr{let z ← mHead}[failEv z] = (1 - p) ^ b₀ := by
      simp only [mHead, failEv, prEvent_norm]
      rw [OracleComp.prEvent_bind_const ($ᵗ S)]
      exact prEvent_evalEpochList_none c act hact (sched.index 0) H k
    have htail : Pr{let t ← mTail}[tailEv t] ≤ C * Γ * Pcomp + ι := by
      simpa only [mTail, tailEv, prEvent_norm] using ih sched.tail htail_size
    have hpow_le : (1 - p) ^ b₀ ≤ 1 := pow_le_one₀ zero_le tsub_le_self
    calc
      _ = Pr{let z ← mHead; let t ← mTail}[
            Event ((idealEpochs c act sched H k (Fin.cons z.1 t.1) (Fin.cons z.2.1 t.2.1)
              (Fin.cons z.2.2 t.2.2)).map fun w =>
                (w.salt, w.locktime, w.payload, w.row))] := hsplit
      _ ≤ Pr{let z ← mHead; let t ← mTail}[headEv z ∨ (failEv z ∧ tailEv t)] := by
          refine prEvent_bind_mono' _ _ _ fun z _ => prEvent_mono _ _ _ fun t ht => ?_
          rw [idealEpochs_cons] at ht
          cases h0 : evalEpochList c act (sched.index 0) H k z.2.1 z.2.2 with
          | some x =>
            rcases x with ⟨j, lt, g, w⟩
            simp only [h0, Option.map_some] at ht
            exact Or.inl ⟨j, lt, g, w, h0, ht⟩
          | none =>
            simp only [h0, Option.map_map] at ht
            exact Or.inr ⟨h0, ht⟩
      _ ≤ Pr{let z ← mHead; let t ← mTail}[headEv z] +
          Pr{let z ← mHead; let t ← mTail}[failEv z ∧ tailEv t] := by
          have h := prEvent_or_le
            (do let z ← mHead; let t ← mTail; pure (z, t) : ProbComp _)
            (fun p => headEv p.1) (fun p => failEv p.1 ∧ tailEv p.2)
          simpa only [prEvent_norm] using h
      _ ≤ C * (1 - (1 - p) ^ b₀) * Γ * Pcomp + (1 - p) ^ b₀ * (C * Γ * Pcomp + ι) := by
          refine add_le_add ((pr_drop_le _ _ headEv).trans hhead) ?_
          rw [prEvent_bind_bind_and, hfail]
          gcongr
      _ = ((1 - (1 - p) ^ b₀) + (1 - p) ^ b₀) * (C * Γ * Pcomp) + (1 - p) ^ b₀ * ι := by
          ring
      _ = 1 * (C * Γ * Pcomp) + (1 - p) ^ b₀ * ι := by
          rw [tsub_add_cancel_of_le hpow_le]
      _ ≤ C * Γ * Pcomp + ι := by
          rw [one_mul]
          gcongr
          exact mul_le_of_le_one_left' hpow_le

/-- Single-epoch joint domination for the mask-leakage game (preserving `μ` and `lt = act (idx j) μ`). -/
theorem epochJointDominatedMask
    [Fintype S] [Fintype L] [DecidableEq L]
    [SampleableType S] [SampleableType L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} [NeZero b] (idx : Fin b ↪ L)
    (sim : Simulator X V P N S_sig t G W) (Γ C : ℝ≥0∞)
    (H : X → V) (k : K) (Event : S × L × L × G × (L → W) → Prop)
    (hk : GeneratedKey c H k) (hΓ : SimulatableOnKeygen c sim Γ)
    (hratio : ratioOKENN b (successProb c H k) C) :
    Pr{let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
      ∃ j lt g w, evalEpochList c act idx H k μ row = some (j, lt, g, w) ∧
        Event (s, lt, μ, g, row)] ≤
      C * (1 - (1 - successProb c H k) ^ b) * Γ *
        Pr{let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let row ← $ᵗ (L → W)
           let simT ← sim (c.base.pk k)}[
          ∃ o ∈ c.simOut H k simT,
            Event (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2)] := by
  set p := successProb c H k
  set Pj : Fin b → ℝ≥0∞ := fun j =>
    Pr{let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)}[
      ∃ o ∈ c.simOut H k simT,
        Event (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2)]
  have hdrop :
      Pr{let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
        ∃ j lt g w, evalEpochList c act idx H k μ row = some (j, lt, g, w) ∧
          Event (s, lt, μ, g, row)] ≤
      ∑ j : Fin b, Pr{let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
        ∃ g, c.search H k (row (act (idx j) μ)) = some g ∧
          Event (s, act (idx j) μ, μ, g, row)] := by
    have h1 :
        Pr{let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
          ∃ j lt g w, evalEpochList c act idx H k μ row = some (j, lt, g, w) ∧
            Event (s, lt, μ, g, row)] ≤
        Pr{let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
          ∃ j : Fin b, ∃ g, c.search H k (row (act (idx j) μ)) = some g ∧
            Event (s, act (idx j) μ, μ, g, row)] := by
      refine prEvent_bind_mono' _ _ _ fun s _ => prEvent_bind_mono' _ _ _ fun μ _ =>
        prEvent_mono _ _ _ fun row h => ?_
      obtain ⟨j, lt, g, w, heval, hEv⟩ := h
      obtain ⟨rfl, rfl, hsearch, _⟩ := evalEpochList_eq_some c act idx H k μ row heval
      exact ⟨j, g, hsearch, hEv⟩
    have h2 := prEvent_exists_le
      (do let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W); pure (s, μ, row) : ProbComp _)
      (fun (j : Fin b) (z : S × L × (L → W)) =>
        ∃ g, c.search H k (z.2.2 (act (idx j) z.2.1)) = some g ∧
          Event (z.1, act (idx j) z.2.1, z.2.1, g, z.2.2))
    exact h1.trans (by simpa only [prEvent_norm] using h2)
  have hj_bound : ∀ j : Fin b,
      Pr{let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
        ∃ g, c.search H k (row (act (idx j) μ)) = some g ∧
          Event (s, act (idx j) μ, μ, g, row)] ≤
      Γ * p * Pj j := by
    intro j
    refine prEvent_bind_le_const_mul ($ᵗ S) _ _ (Γ * p) fun s _ => ?_
    refine prEvent_bind_le_const_mul ($ᵗ L) _ _ (Γ * p) fun μ _ => ?_
    set lt := act (idx j) μ
    rw [prEvent_uniformTable_update (R := fun _ : L => W) lt,
      pr_swap ($ᵗ W) ($ᵗ (L → W))]
    simp only [Function.update_self]
    refine prEvent_bind_le_const_mul ($ᵗ (L → W)) _ _ (Γ * p) fun row _ => ?_
    exact hΓ.dominates H k hk {o | Event (s, lt, μ, o.1, Function.update row lt o.2)}
  have hsum_j :
      ∑ j : Fin b, Pj j =
      (b : ℝ≥0∞) *
        Pr{let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let row ← $ᵗ (L → W)
           let simT ← sim (c.base.pk k)}[
          ∃ o ∈ c.simOut H k simT,
            Event (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2)] := by
    have havg := SampleableType.natCast_card_mul_prEvent_uniformSample_bind (α := Fin b)
      (fun j => do
        let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)
        pure (∃ o ∈ c.simOut H k simT,
          Event (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2)))
      id
    simp only [Fintype.card_fin, prEvent_norm, id_eq] at havg
    rw [← havg]
    congr 1
    simpa only [prEvent_norm] using prEvent_swap ($ᵗ (Fin b)) ($ᵗ S) _
  calc
    _ ≤ ∑ j : Fin b, (Γ * p * Pj j) := hdrop.trans (Finset.sum_le_sum fun j _ => hj_bound j)
    _ = Γ * p * ∑ j : Fin b, Pj j := by rw [← Finset.mul_sum]
    _ = ((b : ℝ≥0∞) * p) * Γ *
          Pr{let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let row ← $ᵗ (L → W)
             let simT ← sim (c.base.pk k)}[
            ∃ o ∈ c.simOut H k simT,
              Event (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2)] := by
        rw [hsum_j]; ring
    _ ≤ C * (1 - (1 - p) ^ b) * Γ * _ :=
        mul_le_mul' (mul_le_mul' hratio le_rfl) le_rfl

/-- Generic `E`-epoch induction when each epoch `e` is dominated by
    `C * (1 - (1 - p)^(size e)) * Γ * Pbound`. -/
theorem epochRoundsDominated_of_perEpoch
    [Fintype S] [Fintype L] [DecidableEq L]
    [SampleableType S] [SampleableType L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (hact : IsMaskAction act) {E : Nat} (sched : EpochSchedule L E)
    (Γ C : ℝ≥0∞) (H : X → V) (k : K)
    (Event : Option (S × L × L × G × (L → W)) → Prop) (Pbound ι : ℝ≥0∞)
    (hι : Event none → 1 ≤ ι)
    (hper : ∀ e : Fin E,
      Pr{let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
        ∃ j lt g w, evalEpochList c act (sched.index e) H k μ row = some (j, lt, g, w) ∧
          Event (some (s, lt, μ, g, row))] ≤
        C * (1 - (1 - successProb c H k) ^ sched.size e) * Γ * Pbound) :
    Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
      Event ((idealEpochs c act sched H k ss μs rows).map fun w =>
        (w.salt, w.locktime, w.mask, w.payload, w.row))] ≤
      C * Γ * Pbound + ι := by
  set p := successProb c H k
  induction E with
  | zero =>
    by_cases hE : Event none
    · exact (prEvent_le_one _).trans ((hι hE).trans le_add_self)
    · refine le_trans ?_ zero_le
      refine prEvent_bind_le' ($ᵗ (Fin 0 → S)) _ 0 fun ss _ =>
        prEvent_bind_le' ($ᵗ (Fin 0 → L)) _ 0 fun μs _ =>
          (prEvent_eq_zero_of_forall_not _ _ fun rows h => hE (by simpa [idealEpochs] using h)).le
  | succ E ih =>
    set b₀ := sched.size 0
    let headEv (z : S × L × (L → W)) : Prop :=
      ∃ j lt g w, evalEpochList c act (sched.index 0) H k z.2.1 z.2.2 = some (j, lt, g, w) ∧
        Event (some (z.1, lt, z.2.1, g, z.2.2))
    let failEv (z : S × L × (L → W)) : Prop :=
      evalEpochList c act (sched.index 0) H k z.2.1 z.2.2 = none
    let tailEv (t : (Fin E → S) × (Fin E → L) × (Fin E → L → W)) : Prop :=
      Event ((idealEpochs c act sched.tail H k t.1 t.2.1 t.2.2).map fun w =>
        (w.salt, w.locktime, w.mask, w.payload, w.row))
    let mHead : ProbComp (S × L × (L → W)) := do
      let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W); pure (s, μ, row)
    let mTail : ProbComp ((Fin E → S) × (Fin E → L) × (Fin E → L → W)) := do
      let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
      pure (ss, μs, rows)
    have hsplit :
        Pr{let ss ← $ᵗ (Fin (E + 1) → S); let μs ← $ᵗ (Fin (E + 1) → L)
           let rows ← $ᵗ (Fin (E + 1) → L → W)}[
          Event ((idealEpochs c act sched H k ss μs rows).map fun w =>
            (w.salt, w.locktime, w.mask, w.payload, w.row))] =
        Pr{let z ← mHead; let t ← mTail}[
          Event ((idealEpochs c act sched H k (Fin.cons z.1 t.1) (Fin.cons z.2.1 t.2.1)
            (Fin.cons z.2.2 t.2.2)).map fun w =>
              (w.salt, w.locktime, w.mask, w.payload, w.row))] := by
      simp only [mHead, mTail, prEvent_norm]
      rw [prEvent_bind_finCons]
      refine prEvent_bind_congr' ($ᵗ S) _ _ fun s => ?_
      have hstep1 :
          Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin (E + 1) → L)
             let rows ← $ᵗ (Fin (E + 1) → L → W)}[
            Event ((idealEpochs c act sched H k (Fin.cons s ss) μs rows).map
              fun (w : EpochWin S L W G sched) => (w.salt, w.locktime, w.mask, w.payload, w.row))] =
          Pr{let ss ← $ᵗ (Fin E → S); let μ ← $ᵗ L; let μs ← $ᵗ (Fin E → L)
             let row ← $ᵗ (L → W); let rows ← $ᵗ (Fin E → L → W)}[
            Event ((idealEpochs c act sched H k (Fin.cons s ss) (Fin.cons μ μs)
              (Fin.cons row rows)).map
              fun (w : EpochWin S L W G sched) => (w.salt, w.locktime, w.mask, w.payload, w.row))] := by
        refine prEvent_bind_congr' ($ᵗ (Fin E → S)) _ _ fun ss => ?_
        rw [prEvent_bind_finCons]
        refine prEvent_bind_congr' ($ᵗ L) _ _ fun μ => ?_
        refine prEvent_bind_congr' ($ᵗ (Fin E → L)) _ _ fun μs => ?_
        simpa only [prEvent_norm] using prEvent_bind_finCons
          (fun (rows : Fin (E + 1) → L → W) =>
            pure (Event ((idealEpochs c act sched H k (Fin.cons s ss) (Fin.cons μ μs) rows).map
              fun (w : EpochWin S L W G sched) => (w.salt, w.locktime, w.mask, w.payload, w.row))))
      rw [hstep1, prEvent_swap ($ᵗ (Fin E → S)) ($ᵗ L)]
      refine prEvent_bind_congr' ($ᵗ L) _ _ fun μ => ?_
      have hstep2 :
          Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
             let row ← $ᵗ (L → W); let rows ← $ᵗ (Fin E → L → W)}[
            Event ((idealEpochs c act sched H k (Fin.cons s ss) (Fin.cons μ μs)
              (Fin.cons row rows)).map
              fun (w : EpochWin S L W G sched) => (w.salt, w.locktime, w.mask, w.payload, w.row))] =
          Pr{let ss ← $ᵗ (Fin E → S); let row ← $ᵗ (L → W)
             let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
            Event ((idealEpochs c act sched H k (Fin.cons s ss) (Fin.cons μ μs)
              (Fin.cons row rows)).map
              fun (w : EpochWin S L W G sched) => (w.salt, w.locktime, w.mask, w.payload, w.row))] :=
        prEvent_bind_congr' ($ᵗ (Fin E → S)) _ _ fun ss =>
          prEvent_swap ($ᵗ (Fin E → L)) ($ᵗ (L → W)) _
      rw [hstep2]
      exact prEvent_swap ($ᵗ (Fin E → S)) ($ᵗ (L → W)) _
    have hhead : Pr{let z ← mHead}[headEv z] ≤ C * (1 - (1 - p) ^ b₀) * Γ * Pbound := by
      simpa only [mHead, headEv, prEvent_norm] using hper 0
    have hfail : Pr{let z ← mHead}[failEv z] = (1 - p) ^ b₀ := by
      simp only [mHead, failEv, prEvent_norm]
      rw [OracleComp.prEvent_bind_const ($ᵗ S)]
      exact prEvent_evalEpochList_none c act hact (sched.index 0) H k
    have htail : Pr{let t ← mTail}[tailEv t] ≤ C * Γ * Pbound + ι := by
      simpa only [mTail, tailEv, prEvent_norm] using ih sched.tail fun e => hper e.succ
    have hpow_le : (1 - p) ^ b₀ ≤ 1 := pow_le_one₀ zero_le tsub_le_self
    calc
      _ = Pr{let z ← mHead; let t ← mTail}[
            Event ((idealEpochs c act sched H k (Fin.cons z.1 t.1) (Fin.cons z.2.1 t.2.1)
              (Fin.cons z.2.2 t.2.2)).map fun w =>
                (w.salt, w.locktime, w.mask, w.payload, w.row))] := hsplit
      _ ≤ Pr{let z ← mHead; let t ← mTail}[headEv z ∨ (failEv z ∧ tailEv t)] := by
          refine prEvent_bind_mono' _ _ _ fun z _ => prEvent_mono _ _ _ fun t ht => ?_
          rw [idealEpochs_cons] at ht
          cases h0 : evalEpochList c act (sched.index 0) H k z.2.1 z.2.2 with
          | some x =>
            rcases x with ⟨j, lt, g, w⟩
            simp only [h0, Option.map_some] at ht
            exact Or.inl ⟨j, lt, g, w, h0, ht⟩
          | none =>
            simp only [h0, Option.map_map] at ht
            exact Or.inr ⟨h0, ht⟩
      _ ≤ Pr{let z ← mHead; let t ← mTail}[headEv z] +
          Pr{let z ← mHead; let t ← mTail}[failEv z ∧ tailEv t] := by
          have h := prEvent_or_le
            (do let z ← mHead; let t ← mTail; pure (z, t) : ProbComp _)
            (fun p => headEv p.1) (fun p => failEv p.1 ∧ tailEv p.2)
          simpa only [prEvent_norm] using h
      _ ≤ C * (1 - (1 - p) ^ b₀) * Γ * Pbound + (1 - p) ^ b₀ * (C * Γ * Pbound + ι) := by
          refine add_le_add ((pr_drop_le _ _ headEv).trans hhead) ?_
          rw [prEvent_bind_bind_and, hfail]
          gcongr
      _ = ((1 - (1 - p) ^ b₀) + (1 - p) ^ b₀) * (C * Γ * Pbound) + (1 - p) ^ b₀ * ι := by
          ring
      _ = 1 * (C * Γ * Pbound) + (1 - p) ^ b₀ * ι := by
          rw [tsub_add_cancel_of_le hpow_le]
      _ ≤ C * Γ * Pbound + ι := by
          rw [one_mul]
          gcongr
          exact mul_le_of_le_one_left' hpow_le

end EpochDomination

section Step2Endpoints

variable {X V K P N S_sig M S L W G : Type} {t : Nat}

/-- Helper: `badHEpoch ∧ outcomeSaltFresh` expressed solely in terms of `(salt, lt, g, row)`. -/
def badHEpochFreshEv [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (chal : M × (S × L) → W) (k : K) (a : Tree X V M (S × L) W G) :
    Option (S × L × G × (L → W)) → Prop
  | none =>
    match a.run H chal with
    | .output _ _ g => c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true
    | .request _ next =>
      let out := (next none).run H chal
      c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
        c.baseOf out.2.2 ∉ c.base.mall H (c.base.pk k) Requests.empty
  | some (s, lt, g, row) =>
    match a.run H chal with
    | .output _ _ g' => c.base.verify H (c.base.pk k) (c.baseOf g').1 (c.baseOf g').2 = true
    | .request m next =>
      let chal' : M × (S × L) → W :=
        fun l => if l.1 = m ∧ l.2.1 = s then row l.2.2 else chal l
      let out := (next (some ((s, lt), g))).run H chal'
      (c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
        c.baseOf out.2.2 ∉ c.base.mall H (c.base.pk k) (c.full g)) ∧
        saltFresh H chal a m s

theorem badHEpochFreshEv_iff [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K) (a : Tree X V M (S × L) W G)
    (r : Option (EpochWin S L W G sched)) :
    badHEpochFreshEv c H chal k a
      (r.map fun w => (w.salt, w.locktime, w.payload, w.row)) ↔
    (badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r) := by
  cases r with
  | none =>
    simp only [Option.map_none, badHEpochFreshEv, badHEpoch, outcomeSaltFresh,
      EpochWin.pub, patchEpoch, releasedEpoch]
    cases a.run H chal <;> simp
  | some w =>
    simp only [Option.map_some, badHEpochFreshEv, badHEpoch, outcomeSaltFresh,
      EpochWin.pub, patchEpoch, releasedEpoch]
    cases a.run H chal <;> simp

/-- `swapSliceGen` converts the Step 2 comparison probability into `simTree` winning probability. -/
theorem swapSlice_simTree_le
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (sim : Simulator X V P N S_sig t G W) (Γ : ℝ≥0∞)
    (H : X → V) (k : K) (a : Tree X V M (S × L) W G)
    (hk : GeneratedKey c H k) (hΓ : SimulatableOnKeygen c sim Γ) :
    Pr{let chal ← $ᵗ (M × (S × L) → W)
       let s ← $ᵗ S; let lt ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)}[
      ∃ o ∈ c.simOut H k simT,
        badHEpochFreshEv c H chal k a (some (s, lt, o.1, Function.update row lt o.2))] ≤
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρ ← $ᵗ (S × L); let simT ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ simT a)] := by
  let reqMsg : Move X V M (S × L) W G → Option M
    | .output _ _ _ => none
    | .request m _ => some m
  have h1 :
      Pr{let chal ← $ᵗ (M × (S × L) → W)
         let s ← $ᵗ S; let lt ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)}[
        ∃ o ∈ c.simOut H k simT,
          badHEpochFreshEv c H chal k a (some (s, lt, o.1, Function.update row lt o.2))] =
      Pr{let s ← $ᵗ S; let lt ← $ᵗ L; let simT ← sim (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W); let row ← $ᵗ (L → W)}[
        ∃ o ∈ c.simOut H k simT,
          badHEpochFreshEv c H chal k a (some (s, lt, o.1, Function.update row lt o.2))] := by
    rw [prEvent_swap ($ᵗ (M × (S × L) → W)) ($ᵗ S)]
    refine prEvent_bind_congr' ($ᵗ S) _ _ fun s => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → W)) ($ᵗ L)]
    refine prEvent_bind_congr' ($ᵗ L) _ _ fun lt => ?_
    rw [pr_swap_last ($ᵗ (M × (S × L) → W)) ($ᵗ (L → W)) (sim (c.base.pk k))]
    exact pr_swap_first ($ᵗ (M × (S × L) → W)) (sim (c.base.pk k)) ($ᵗ (L → W)) _
  have h2 :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρ ← $ᵗ (S × L); let simT ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ simT a)] =
      Pr{let s ← $ᵗ S; let lt ← $ᵗ L; let simT ← sim (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)}[
        Malleable.wins c.base H k (c.simTree chal (s, lt) simT a)] := by
    rw [prEvent_swap ($ᵗ (M × (S × L) → W)) ($ᵗ (S × L))]
    have hprod :
        Pr{let ρ ← $ᵗ (S × L); let chal ← $ᵗ (M × (S × L) → W); let simT ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (c.simTree chal ρ simT a)] =
        Pr{let s ← $ᵗ S; let lt ← $ᵗ L; let chal ← $ᵗ (M × (S × L) → W)
           let simT ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (c.simTree chal (s, lt) simT a)] := by
      have heq : (do let s ← $ᵗ S; let lt ← $ᵗ L; pure (s, lt)) =ᵈ ($ᵗ (S × L) : ProbComp _) :=
        SampleableType.evalDistEq_uniformSample_pair_of_bijective Function.bijective_id
      have hb := heq.bind_left (fun ρ => do
        let chal ← $ᵗ (M × (S × L) → W); let simT ← sim (c.base.pk k)
        pure (Malleable.wins c.base H k (c.simTree chal ρ simT a)))
      simpa only [prEvent_norm, id_eq] using (hb.prEvent_eq id).symm
    rw [hprod]
    refine prEvent_bind_congr' ($ᵗ S) _ _ fun s => ?_
    refine prEvent_bind_congr' ($ᵗ L) _ _ fun lt => ?_
    exact pr_swap ($ᵗ (M × (S × L) → W)) (sim (c.base.pk k)) _
  rw [h1, h2]
  refine prEvent_bind_mono' ($ᵗ S) _ _ fun s _ => ?_
  refine prEvent_bind_mono' ($ᵗ L) _ _ fun lt _ => ?_
  refine prEvent_bind_mono' (sim (c.base.pk k)) _ _ fun simT hsimT => ?_
  obtain ⟨g, w, hrun⟩ := hΓ.requests H k hk simT hsimT
  have hswap := SampleableType.prEvent_uniformSample_comp_of_bijective
    (swapSliceGen_bijective reqMsg H a s)
    (fun z : (M × (S × L) → W) × (L → W) =>
      Malleable.wins c.base H k (c.simTree z.1 (s, lt) simT a))
  have hrhs :
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[
        Malleable.wins c.base H k (c.simTree chal (s, lt) simT a)] =
      Pr{let chal ← $ᵗ (M × (S × L) → W); let row ← $ᵗ (L → W)}[
        Malleable.wins c.base H k (c.simTree (swapSliceGen reqMsg H a s (chal, row)).1 (s, lt) simT a)] := by
    rw [← SampleableType.prEvent_uniformSample_prod
      (p := fun z : (M × (S × L) → W) × (L → W) =>
        Malleable.wins c.base H k (c.simTree (swapSliceGen reqMsg H a s z).1 (s, lt) simT a)),
      hswap, SampleableType.prEvent_uniformSample_prod]
    rw [pr_swap ($ᵗ (M × (S × L) → W)) ($ᵗ (L → W))]
    exact (OracleComp.prEvent_bind_const ($ᵗ (L → W)) _).symm
  rw [hrhs]
  refine prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun row h => ?_
  obtain ⟨o, ho, hEv⟩ := h
  simp only [Construction.simOut, hrun, Option.map_some, Option.mem_def, Option.some.injEq] at ho
  subst ho
  refine c.wins_simTree H k (swapSliceGen reqMsg H a s (chal, row)).1 (s, lt) simT a g w hrun ?_
  unfold badHEpochFreshEv at hEv
  unfold Construction.badH
  cases hp : a.run H chal with
  | output m' ρ' g' =>
    simp only [hp] at hEv
    have hsw : (swapSliceGen reqMsg H a s (chal, row)).1 = chal := by
      simp only [swapSliceGen, reqMsg, hp]
    rw [hsw, hp]
    exact hEv
  | request m next =>
    simp only [hp] at hEv
    obtain ⟨⟨hv, hmall⟩, hfresh⟩ := hEv
    have hf : ∀ l ∈ a.labels H chal, l.1 = m → l.2.1 ≠ s := hfresh
    have hsw : (swapSliceGen reqMsg H a s (chal, row)).1 =
        fun l => if l.1 = m ∧ l.2.1 = s then row l.2.2 else chal l := by
      dsimp only [swapSliceGen, reqMsg]
      rw [hp]
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
    rw [hsw]
    set chal' : M × (S × L) → W := fun l => if l.1 = m ∧ l.2.1 = s then row l.2.2 else chal l
    have hcongr := Strategy.run_congr H chal chal' a fun l hl => by
      have hne : ¬ (l.1 = m ∧ l.2.1 = s) := fun ⟨h1, h2⟩ => hf l hl h1 h2
      simp [chal', hne]
    rw [hcongr.1, hp]
    simp only [Introspection.Script.pub, Introspection.Script.patch, Construction.released,
      Option.map_some]
    rw [← patch_update_eq_update_swap chal row m s lt w]
    exact ⟨hv, hmall⟩

/-- **Workstream W2**: Step 2 bound via `swapSlice` involution (`Step2TwoLevelStmt`). -/
theorem step2_twoLevel
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (Γ C : ℝ≥0∞)
    (adv : Adversary X V P M (S × L) W G) :
    Step2TwoLevelStmt c act sched B sim Γ C adv := by
  intro hact hsize hΓ hratio
  have hlhs :
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S)
         let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r] =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)
         let ss ← $ᵗ (Fin E → S)
         let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r] := by
    refine prEvent_bind_congr' ($ᵗ (X → V)) _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × (S × L) → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => do
        let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
        let r := idealEpochs c act sched H ka.1 ss μs rows
        pure (badHEpoch c H chal ka.1 ka.2 r ∧ outcomeSaltFresh H chal ka.2 r))
    simpa only [prEvent_norm] using h
  have hsim :
      Malleable.advantage c.base (c.simReduction sim adv) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)
         let ρ ← $ᵗ (S × L)
         let simT ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ simT a)] := by
    simp only [Malleable.advantage, Malleable.experiment, Construction.simReduction, prEvent_norm]
  have hbot :
      Malleable.advantage c.base (c.botReduction adv) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)}[
        Malleable.wins c.base H k (c.botTree chal a)] := by
    simp only [Malleable.advantage, Malleable.experiment, Construction.botReduction, prEvent_norm]
  rw [hlhs, hsim, hbot]
  have hbind : ∀ (H : X → V) (k : K), GeneratedKey c H k → ∀ (a : Tree X V M (S × L) W G),
      Pr{let chal ← $ᵗ (M × (S × L) → W)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r] ≤
      C * Γ *
        Pr{let chal ← $ᵗ (M × (S × L) → W); let ρ ← $ᵗ (S × L); let simT ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (c.simTree chal ρ simT a)] +
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[
        Malleable.wins c.base H k (c.botTree chal a)] := by
    intro H k hk a
    have hstep :
        Pr{let chal ← $ᵗ (M × (S × L) → W)
           let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
          let r := idealEpochs c act sched H k ss μs rows
          badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r] ≤
        C * Γ *
          Pr{let chal ← $ᵗ (M × (S × L) → W)
             let s ← $ᵗ S; let lt ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)}[
            ∃ o ∈ c.simOut H k simT,
              badHEpochFreshEv c H chal k a (some (s, lt, o.1, Function.update row lt o.2))] +
        Pr{let chal ← $ᵗ (M × (S × L) → W)}[
          Malleable.wins c.base H k (c.botTree chal a)] := by
      have key := prEvent_bind_le_combo ($ᵗ (M × (S × L) → W))
        (fun chal => do
          let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
          let r := idealEpochs c act sched H k ss μs rows
          pure (badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r))
        (fun chal => do
          let s ← $ᵗ S; let lt ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)
          pure (∃ o ∈ c.simOut H k simT,
            badHEpochFreshEv c H chal k a (some (s, lt, o.1, Function.update row lt o.2))))
        (fun chal => pure (Malleable.wins c.base H k (c.botTree chal a)))
        (C * Γ) 0
        (fun chal _ => by
          have he := epochRoundsDominated c act sched B sim Γ C H k
            (badHEpochFreshEv c H chal k a)
            (prEvent (pure (Malleable.wins c.base H k (c.botTree chal a)) : ProbComp Prop))
            hact hsize hk hΓ hratio
            (fun hnone => by
              have hbh : c.badH H chal k a none := by
                unfold badHEpochFreshEv at hnone
                unfold Construction.badH
                cases hp : a.run H chal <;> simpa [hp, Introspection.Script.pub,
                  Introspection.Script.patch, Construction.released] using hnone
              simp [c.wins_botTree H k chal a hbh])
          simp only [prEvent_norm, add_zero]
          refine le_trans ?_ he
          refine prEvent_bind_mono' _ _ _ fun ss _ => prEvent_bind_mono' _ _ _ fun μs _ =>
            prEvent_mono _ _ _ fun rows hr => (badHEpochFreshEv_iff c H chal k a _).mpr hr)
      simpa only [prEvent_norm, add_zero] using key
    refine hstep.trans ?_
    gcongr
    exact swapSlice_simTree_le c sim Γ H k a hk hΓ
  have htop := prEvent_bind_le_combo ($ᵗ (X → V))
    (fun H => do
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
      let r := idealEpochs c act sched H k ss μs rows
      pure (badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r))
    (fun H => do
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W); let ρ ← $ᵗ (S × L); let simT ← sim (c.base.pk k)
      pure (Malleable.wins c.base H k (c.simTree chal ρ simT a)))
    (fun H => do
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      pure (Malleable.wins c.base H k (c.botTree chal a)))
    (C * Γ) 0
    (fun H _ => by
      simp only [add_zero]
      have hk_step := prEvent_bind_le_combo (c.base.keygen H)
        (fun k => do
          let a ← adv (c.base.pk k)
          let chal ← $ᵗ (M × (S × L) → W)
          let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
          let r := idealEpochs c act sched H k ss μs rows
          pure (badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r))
        (fun k => do
          let a ← adv (c.base.pk k)
          let chal ← $ᵗ (M × (S × L) → W); let ρ ← $ᵗ (S × L); let simT ← sim (c.base.pk k)
          pure (Malleable.wins c.base H k (c.simTree chal ρ simT a)))
        (fun k => do
          let a ← adv (c.base.pk k)
          let chal ← $ᵗ (M × (S × L) → W)
          pure (Malleable.wins c.base H k (c.botTree chal a)))
        (C * Γ) 0
        (fun k hk => by
          simp only [add_zero]
          have ha_step := prEvent_bind_le_combo (adv (c.base.pk k))
            (fun a => do
              let chal ← $ᵗ (M × (S × L) → W)
              let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
              let r := idealEpochs c act sched H k ss μs rows
              pure (badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r))
            (fun a => do
              let chal ← $ᵗ (M × (S × L) → W); let ρ ← $ᵗ (S × L); let simT ← sim (c.base.pk k)
              pure (Malleable.wins c.base H k (c.simTree chal ρ simT a)))
            (fun a => do
              let chal ← $ᵗ (M × (S × L) → W)
              pure (Malleable.wins c.base H k (c.botTree chal a)))
            (C * Γ) 0
            (fun a _ => by simpa only [prEvent_norm, add_zero] using hbind H k hk a)
          simpa only [prEvent_norm, add_zero] using ha_step)
      simpa only [prEvent_norm, add_zero] using hk_step)
  simpa only [prEvent_norm, add_zero] using htop

/-- Helper: `badHMask ∧ outcomeSaltFreshMask` expressed solely in terms of
    `(salt, locktime, mask, payload, row)`. -/
def badHMaskFreshEv [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (chal : M × (S × L) → W) (k : K) (a : MaskTree X V M S L W G) :
    Option (S × L × L × G × (L → W)) → Prop
  | none =>
    match a.run H chal with
    | .output _ _ g => c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true
    | .request _ next =>
      let out := (next none).run H chal
      c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
        c.baseOf out.2.2 ∉ c.base.mall H (c.base.pk k) Requests.empty
  | some (s, lt, μ, g, row) =>
    match a.run H chal with
    | .output _ _ g' => c.base.verify H (c.base.pk k) (c.baseOf g').1 (c.baseOf g').2 = true
    | .request m next =>
      let chal' : M × (S × L) → W :=
        fun l => if l.1 = m ∧ l.2.1 = s then row l.2.2 else chal l
      let out := (next (some (((s, lt), g), μ))).run H chal'
      (c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
        c.baseOf out.2.2 ∉ c.base.mall H (c.base.pk k) (c.full g)) ∧
        (∀ l ∈ a.labels H chal, l.1 = m → l.2.1 ≠ s)

theorem badHMaskFreshEv_iff [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K) (a : MaskTree X V M S L W G)
    (r : Option (EpochWin S L W G sched)) :
    badHMaskFreshEv c H chal k a
      (r.map fun w => (w.salt, w.locktime, w.mask, w.payload, w.row)) ↔
    (badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r) := by
  cases r with
  | none =>
    simp only [Option.map_none, badHMaskFreshEv, badHMask, outcomeSaltFreshMask,
      EpochWin.pubWithMask, patchEpoch, releasedEpoch]
    cases a.run H chal <;> simp
  | some w =>
    simp only [Option.map_some, badHMaskFreshEv, badHMask, outcomeSaltFreshMask,
      EpochWin.pubWithMask, patchEpoch, releasedEpoch]
    cases a.run H chal <;> simp

/-- `swapSliceGen` for `MaskTree`: converts the Step 2 mask comparison probability into
    `simTreeMask` winning probability. -/
theorem swapSlice_simTreeMask_le
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} [NeZero b] (idx : Fin b ↪ L)
    (sim : Simulator X V P N S_sig t G W) (Γ : ℝ≥0∞)
    (H : X → V) (k : K) (a : MaskTree X V M S L W G)
    (hk : GeneratedKey c H k) (hΓ : SimulatableOnKeygen c sim Γ) :
    Pr{let chal ← $ᵗ (M × (S × L) → W)
       let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let row ← $ᵗ (L → W)
       let simT ← sim (c.base.pk k)}[
      ∃ o ∈ c.simOut H k simT,
        badHMaskFreshEv c H chal k a
          (some (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2))] ≤
      Pr{let chal ← $ᵗ (M × (S × L) → W)
         let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)] := by
  let reqMsg : MaskMove X V M S L W G → Option M
    | .output _ _ _ => none
    | .request m _ => some m
  have h1 :
      Pr{let chal ← $ᵗ (M × (S × L) → W)
         let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let row ← $ᵗ (L → W)
         let simT ← sim (c.base.pk k)}[
        ∃ o ∈ c.simOut H k simT,
          badHMaskFreshEv c H chal k a
            (some (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2))] =
      Pr{let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W); let row ← $ᵗ (L → W)}[
        ∃ o ∈ c.simOut H k simT,
          badHMaskFreshEv c H chal k a
            (some (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2))] := by
    rw [prEvent_swap ($ᵗ (M × (S × L) → W)) ($ᵗ S)]
    refine prEvent_bind_congr' ($ᵗ S) _ _ fun s => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → W)) ($ᵗ (Fin b))]
    refine prEvent_bind_congr' ($ᵗ (Fin b)) _ _ fun j => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → W)) ($ᵗ L)]
    refine prEvent_bind_congr' ($ᵗ L) _ _ fun μ => ?_
    rw [pr_swap_last ($ᵗ (M × (S × L) → W)) ($ᵗ (L → W)) (sim (c.base.pk k))]
    exact pr_swap_first ($ᵗ (M × (S × L) → W)) (sim (c.base.pk k)) ($ᵗ (L → W)) _
  have h2 :
      Pr{let chal ← $ᵗ (M × (S × L) → W)
         let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)] =
      Pr{let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)}[
        Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)] := by
    rw [prEvent_swap ($ᵗ (M × (S × L) → W)) ($ᵗ S)]
    refine prEvent_bind_congr' ($ᵗ S) _ _ fun s => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → W)) ($ᵗ (Fin b))]
    refine prEvent_bind_congr' ($ᵗ (Fin b)) _ _ fun j => ?_
    rw [prEvent_swap ($ᵗ (M × (S × L) → W)) ($ᵗ L)]
    refine prEvent_bind_congr' ($ᵗ L) _ _ fun μ => ?_
    exact pr_swap ($ᵗ (M × (S × L) → W)) (sim (c.base.pk k)) _
  rw [h1, h2]
  refine prEvent_bind_mono' ($ᵗ S) _ _ fun s _ => ?_
  refine prEvent_bind_mono' ($ᵗ (Fin b)) _ _ fun j _ => ?_
  refine prEvent_bind_mono' ($ᵗ L) _ _ fun μ _ => ?_
  refine prEvent_bind_mono' (sim (c.base.pk k)) _ _ fun simT hsimT => ?_
  obtain ⟨g, w, hrun⟩ := hΓ.requests H k hk simT hsimT
  let lt := act (idx j) μ
  have hswap := SampleableType.prEvent_uniformSample_comp_of_bijective
    (swapSliceGen_bijective reqMsg H a s)
    (fun z : (M × (S × L) → W) × (L → W) =>
      Malleable.wins c.base H k (simTreeMask c z.1 s lt μ simT a))
  have hrhs :
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[
        Malleable.wins c.base H k (simTreeMask c chal s lt μ simT a)] =
      Pr{let chal ← $ᵗ (M × (S × L) → W); let row ← $ᵗ (L → W)}[
        Malleable.wins c.base H k
          (simTreeMask c (swapSliceGen reqMsg H a s (chal, row)).1 s lt μ simT a)] := by
    rw [← SampleableType.prEvent_uniformSample_prod
      (p := fun z : (M × (S × L) → W) × (L → W) =>
        Malleable.wins c.base H k
          (simTreeMask c (swapSliceGen reqMsg H a s z).1 s lt μ simT a)),
      hswap, SampleableType.prEvent_uniformSample_prod]
    rw [pr_swap ($ᵗ (M × (S × L) → W)) ($ᵗ (L → W))]
    exact (OracleComp.prEvent_bind_const ($ᵗ (L → W)) _).symm
  rw [hrhs]
  refine prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun row h => ?_
  obtain ⟨o, ho, hEv⟩ := h
  simp only [Construction.simOut, hrun, Option.map_some, Option.mem_def, Option.some.injEq] at ho
  subst ho
  refine wins_simTreeMask c H k (swapSliceGen reqMsg H a s (chal, row)).1 s lt μ simT a g w hrun ?_
  unfold badHMaskFreshEv at hEv
  cases hp : a.run H chal with
  | output m' ρ' g' =>
    simp only [hp] at hEv
    have hsw : (swapSliceGen reqMsg H a s (chal, row)).1 = chal := by
      simp only [swapSliceGen, reqMsg, hp]
    rw [hsw, hp]
    exact hEv
  | request m next =>
    simp only [hp] at hEv
    obtain ⟨⟨hv, hmall⟩, hf⟩ := hEv
    have hsw : (swapSliceGen reqMsg H a s (chal, row)).1 =
        fun l => if l.1 = m ∧ l.2.1 = s then row l.2.2 else chal l := by
      dsimp only [swapSliceGen, reqMsg]
      rw [hp]
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
    rw [hsw]
    set chal' : M × (S × L) → W := fun l => if l.1 = m ∧ l.2.1 = s then row l.2.2 else chal l
    have hcongr := Strategy.run_congr H chal chal' a fun l hl => by
      have hne : ¬ (l.1 = m ∧ l.2.1 = s) := fun ⟨h1, h2⟩ => hf l hl h1 h2
      simp [chal', hne]
    rw [hcongr.1, hp]
    dsimp only
    rw [← patch_update_eq_update_swap chal row m s lt w]
    exact ⟨hv, hmall⟩

/-- **Workstream W2**: Step 2 bound for winner-mask leakage on uniform schedules
    (`Step2MaskLeakStmt`). -/
theorem step2_maskLeak
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} [NeZero b] (idx : Fin b ↪ L) (E : Nat)
    (sim : Simulator X V P N S_sig t G W) (Γ C : ℝ≥0∞)
    (adv : MaskAdversary X V P M S L W G) :
    Step2MaskLeakStmt c act idx E sim Γ C adv := by
  intro hact hΓ hratio
  have hlhs :
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act (EpochSchedule.uniform idx E) H k ss μs rows
        badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act (EpochSchedule.uniform idx E) H k ss μs rows
        badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] := by
    refine prEvent_bind_congr' ($ᵗ (X → V)) _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × (S × L) → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => do
        let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
        let r := idealEpochs c act (EpochSchedule.uniform idx E) H ka.1 ss μs rows
        pure (badHMask c H chal ka.1 ka.2 r ∧ outcomeSaltFreshMask H chal ka.2 r))
    simpa only [prEvent_norm] using h
  have hsim :
      Malleable.advantage c.base (simReductionMask c act idx sim adv) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)
         let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)] := by
    simp only [Malleable.advantage, Malleable.experiment, simReductionMask, prEvent_norm]
  have hbot :
      Malleable.advantage c.base (botReductionMask c adv) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)}[
        Malleable.wins c.base H k (botTreeMask c chal a)] := by
    simp only [Malleable.advantage, Malleable.experiment, botReductionMask, prEvent_norm]
  rw [hlhs, hsim, hbot]
  have hbind : ∀ (H : X → V) (k : K), GeneratedKey c H k → ∀ (a : MaskTree X V M S L W G),
      Pr{let chal ← $ᵗ (M × (S × L) → W)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act (EpochSchedule.uniform idx E) H k ss μs rows
        badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] ≤
      C * Γ *
        Pr{let chal ← $ᵗ (M × (S × L) → W)
           let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)] +
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[
        Malleable.wins c.base H k (botTreeMask c chal a)] := by
    intro H k hk a
    have hstep :
        Pr{let chal ← $ᵗ (M × (S × L) → W)
           let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
          let r := idealEpochs c act (EpochSchedule.uniform idx E) H k ss μs rows
          badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] ≤
        C * Γ *
          Pr{let chal ← $ᵗ (M × (S × L) → W)
             let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let row ← $ᵗ (L → W)
             let simT ← sim (c.base.pk k)}[
            ∃ o ∈ c.simOut H k simT,
              badHMaskFreshEv c H chal k a
                (some (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2))] +
        Pr{let chal ← $ᵗ (M × (S × L) → W)}[
          Malleable.wins c.base H k (botTreeMask c chal a)] := by
      have key := prEvent_bind_le_combo ($ᵗ (M × (S × L) → W))
        (fun chal => do
          let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
          let r := idealEpochs c act (EpochSchedule.uniform idx E) H k ss μs rows
          pure (badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r))
        (fun chal => do
          let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let row ← $ᵗ (L → W)
          let simT ← sim (c.base.pk k)
          pure (∃ o ∈ c.simOut H k simT,
            badHMaskFreshEv c H chal k a
              (some (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2))))
        (fun chal => pure (Malleable.wins c.base H k (botTreeMask c chal a)))
        (C * Γ) 0
        (fun chal _ => by
          have he := epochRoundsDominated_of_perEpoch c act hact (EpochSchedule.uniform idx E)
            Γ C H k (badHMaskFreshEv c H chal k a)
            (Pr{let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let row ← $ᵗ (L → W)
                let simT ← sim (c.base.pk k)}[
              ∃ o ∈ c.simOut H k simT,
                badHMaskFreshEv c H chal k a
                  (some (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2))])
            (prEvent (pure (Malleable.wins c.base H k (botTreeMask c chal a)) : ProbComp Prop))
            (fun hnone => by
              have hbm : badHMask c (sched := EpochSchedule.uniform idx E) H chal k a none := by
                have := (badHMaskFreshEv_iff c (sched := EpochSchedule.uniform idx E) H chal k a none).mp hnone
                exact this.1
              simp [wins_botTreeMask c H k chal a hbm])
            (fun e => by
              exact epochJointDominatedMask c act idx sim Γ C H k
                (fun x => badHMaskFreshEv c H chal k a (some x)) hk hΓ (hratio H k hk))
          simp only [prEvent_norm, add_zero]
          refine le_trans ?_ he
          refine prEvent_bind_mono' _ _ _ fun ss _ => prEvent_bind_mono' _ _ _ fun μs _ =>
            prEvent_mono _ _ _ fun rows hr => (badHMaskFreshEv_iff c H chal k a _).mpr hr)
      simpa only [prEvent_norm, add_zero] using key
    refine hstep.trans ?_
    gcongr
    exact swapSlice_simTreeMask_le c act idx sim Γ H k a hk hΓ
  have htop := prEvent_bind_le_combo ($ᵗ (X → V))
    (fun H => do
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
      let r := idealEpochs c act (EpochSchedule.uniform idx E) H k ss μs rows
      pure (badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r))
    (fun H => do
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)
      pure (Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)))
    (fun H => do
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      pure (Malleable.wins c.base H k (botTreeMask c chal a)))
    (C * Γ) 0
    (fun H _ => by
      simp only [add_zero]
      have hk_step := prEvent_bind_le_combo (c.base.keygen H)
        (fun k => do
          let a ← adv (c.base.pk k)
          let chal ← $ᵗ (M × (S × L) → W)
          let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
          let r := idealEpochs c act (EpochSchedule.uniform idx E) H k ss μs rows
          pure (badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r))
        (fun k => do
          let a ← adv (c.base.pk k)
          let chal ← $ᵗ (M × (S × L) → W)
          let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)
          pure (Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)))
        (fun k => do
          let a ← adv (c.base.pk k)
          let chal ← $ᵗ (M × (S × L) → W)
          pure (Malleable.wins c.base H k (botTreeMask c chal a)))
        (C * Γ) 0
        (fun k hk => by
          simp only [add_zero]
          have ha_step := prEvent_bind_le_combo (adv (c.base.pk k))
            (fun a => do
              let chal ← $ᵗ (M × (S × L) → W)
              let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
              let r := idealEpochs c act (EpochSchedule.uniform idx E) H k ss μs rows
              pure (badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r))
            (fun a => do
              let chal ← $ᵗ (M × (S × L) → W)
              let s ← $ᵗ S; let j ← $ᵗ (Fin b); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)
              pure (Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)))
            (fun a => do
              let chal ← $ᵗ (M × (S × L) → W)
              pure (Malleable.wins c.base H k (botTreeMask c chal a)))
            (C * Γ) 0
            (fun a _ => by simpa only [prEvent_norm, add_zero] using hbind H k hk a)
          simpa only [prEvent_norm, add_zero] using ha_step)
      simpa only [prEvent_norm, add_zero] using hk_step)
  simpa only [prEvent_norm, add_zero] using htop

/-- Helper: every epoch of `EpochSchedule.capped hB idx T` has width either `B` (for non-final
    epochs) or `tailWidth B T` (for the final epoch). -/
theorem capped_epoch_size_cases {B : Nat} (hB : 0 < B) (idx : Fin B ↪ L) (T : Nat)
    (e : Fin ((T + B - 1) / B)) :
    (EpochSchedule.capped hB idx T).size e = B ∨
    (EpochSchedule.capped hB idx T).size e = EpochSchedule.tailWidth B T := by
  simp only [EpochSchedule.capped, EpochSchedule.tailWidth]
  have hE : e.val < (T + B - 1) / B := e.isLt
  have hT_pos : 0 < T := by
    by_contra h
    have hT0 : T = 0 := by omega
    subst hT0
    have : (0 + B - 1) / B = 0 := Nat.div_eq_of_lt (by omega)
    omega
  by_cases hlast : e.val + 1 < (T + B - 1) / B
  · left
    have hq : e.val + 1 ≤ (T - 1) / B := by
      have : (T + B - 1) / B = (T - 1) / B + 1 := by
        have h1 : T + B - 1 = (T - 1) + B := by omega
        rw [h1, Nat.add_div_right _ hB]
      omega
    have hmul : (e.val + 1) * B ≤ T - 1 :=
      (Nat.mul_le_mul_right B hq).trans (Nat.div_mul_le_self (T - 1) B)
    have hle : B ≤ T - e.val * B := by
      have : (e.val + 1) * B = e.val * B + B := Nat.succ_mul e.val B
      omega
    exact Nat.min_eq_left hle
  · right
    have hdiv : (T + B - 1) / B = (T - 1) / B + 1 := by
      have h1 : T + B - 1 = (T - 1) + B := by omega
      rw [h1, Nat.add_div_right _ hB]
    have heval : e.val = (T - 1) / B := by omega
    rw [heval]
    have hdm := Nat.div_add_mod (T - 1) B
    have hmod_lt : (T - 1) % B < B := Nat.mod_lt (T - 1) hB
    have hsub : T - (T - 1) / B * B = (T - 1) % B + 1 := by
      have : (T - 1) / B * B = B * ((T - 1) / B) := Nat.mul_comm _ _
      omega
    rw [hsub, Nat.min_eq_right (by omega : (T - 1) % B + 1 ≤ B)]
    split_ifs with hmod
    · -- `T % B = 0`: write `T = B * (q + 1)` so `T - 1 = B * q + (B - 1)`
      have hTmod : T = B * (T / B) := by
        have := Nat.div_add_mod T B
        omega
      cases hq : T / B with
      | zero =>
        rw [hq, Nat.mul_zero] at hTmod
        omega
      | succ q =>
        have hTq : T = B * q + B := by
          rw [hTmod, hq, Nat.mul_add, Nat.mul_one]
        have hTm1 : T - 1 = B * q + (B - 1) := by omega
        have hrem : (T - 1) % B = B - 1 := by
          rw [hTm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
    · have hT : T = B * (T / B) + T % B := (Nat.div_add_mod T B).symm
      have hmod_pos : 0 < T % B := Nat.pos_of_ne_zero hmod
      have hmod_lt' : T % B < B := Nat.mod_lt T hB
      have h1 : T - 1 = B * (T / B) + (T % B - 1) := by omega
      have h2 : (T - 1) % B = T % B - 1 := by
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Helper: transporting existence of an `evalEpochList` winner across equal widths `b₁ = b₂`
    when the two index embeddings agree on `Fin.cast hb`. -/
theorem evalEpochList_exists_of_cast (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b₁ b₂ : Nat} (hb : b₁ = b₂)
    (idx₁ : Fin b₁ ↪ L) (idx₂ : Fin b₂ ↪ L)
    (hidx : ∀ j : Fin b₁, idx₁ j = idx₂ (j.cast hb))
    (H : X → V) (k : K) (μ : L) (row : L → W) (P : L → G → W → Prop) :
    (∃ j lt g w, evalEpochList c act idx₁ H k μ row = some (j, lt, g, w) ∧ P lt g w) ↔
    (∃ j lt g w, evalEpochList c act idx₂ H k μ row = some (j, lt, g, w) ∧ P lt g w) := by
  subst hb
  have hfun : idx₁ = idx₂ := by
    ext j
    exact hidx j
  subst hfun
  rfl

/-- **Workstream W2**: Step 2 bound for winner-mask leakage on capped schedules
    (`Step2MaskLeakCapStmt`). -/
theorem step2_maskLeak_cap
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {B : Nat} (hB : 0 < B) [NeZero B] (idx : Fin B ↪ L)
    (T : Nat) (_hT : 0 < T) [NeZero (EpochSchedule.tailWidth B T)]
    (sim : Simulator X V P N S_sig t G W) (Γ C : ℝ≥0∞)
    (adv : MaskAdversary X V P M S L W G) :
    Step2MaskLeakCapStmt c act hB idx T _hT sim Γ C adv := by
  intro hact hΓ hratio
  set E := (T + B - 1) / B
  set sched := EpochSchedule.capped hB idx T
  set idxTail := EpochSchedule.tailIndex hB idx T
  have hlhs :
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] := by
    refine prEvent_bind_congr' ($ᵗ (X → V)) _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × (S × L) → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => do
        let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
        let r := idealEpochs c act sched H ka.1 ss μs rows
        pure (badHMask c H chal ka.1 ka.2 r ∧ outcomeSaltFreshMask H chal ka.2 r))
    simpa only [prEvent_norm] using h
  have hsim1 :
      Malleable.advantage c.base (simReductionMask c act idx sim adv) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)
         let s ← $ᵗ S; let j ← $ᵗ (Fin B); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)] := by
    simp only [Malleable.advantage, Malleable.experiment, simReductionMask, prEvent_norm]
  have hsim2 :
      Malleable.advantage c.base (simReductionMask c act idxTail sim adv) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)
         let s ← $ᵗ S; let j ← $ᵗ (Fin (EpochSchedule.tailWidth B T))
         let μ ← $ᵗ L; let simT ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (simTreeMask c chal s (act (idxTail j) μ) μ simT a)] := by
    simp only [Malleable.advantage, Malleable.experiment, simReductionMask, prEvent_norm]
  have hbot :
      Malleable.advantage c.base (botReductionMask c adv) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → W)}[
        Malleable.wins c.base H k (botTreeMask c chal a)] := by
    simp only [Malleable.advantage, Malleable.experiment, botReductionMask, prEvent_norm]
  rw [hlhs, hsim1, hsim2, hbot]
  have hbind : ∀ (H : X → V) (k : K), GeneratedKey c H k → ∀ (a : MaskTree X V M S L W G),
      Pr{let chal ← $ᵗ (M × (S × L) → W)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] ≤
      C * Γ * (
        Pr{let chal ← $ᵗ (M × (S × L) → W)
           let s ← $ᵗ S; let j ← $ᵗ (Fin B); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)] +
        Pr{let chal ← $ᵗ (M × (S × L) → W)
           let s ← $ᵗ S; let j ← $ᵗ (Fin (EpochSchedule.tailWidth B T))
           let μ ← $ᵗ L; let simT ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (simTreeMask c chal s (act (idxTail j) μ) μ simT a)]) +
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[
        Malleable.wins c.base H k (botTreeMask c chal a)] := by
    intro H k hk a
    have hstep :
        Pr{let chal ← $ᵗ (M × (S × L) → W)
           let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
          let r := idealEpochs c act sched H k ss μs rows
          badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] ≤
        C * Γ * (
          Pr{let chal ← $ᵗ (M × (S × L) → W)
             let s ← $ᵗ S; let j ← $ᵗ (Fin B); let μ ← $ᵗ L; let row ← $ᵗ (L → W)
             let simT ← sim (c.base.pk k)}[
            ∃ o ∈ c.simOut H k simT,
              badHMaskFreshEv c H chal k a
                (some (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2))] +
          Pr{let chal ← $ᵗ (M × (S × L) → W)
             let s ← $ᵗ S; let j ← $ᵗ (Fin (EpochSchedule.tailWidth B T))
             let μ ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)}[
            ∃ o ∈ c.simOut H k simT,
              badHMaskFreshEv c H chal k a
                (some (s, act (idxTail j) μ, μ, o.1, Function.update row (act (idxTail j) μ) o.2))]) +
        Pr{let chal ← $ᵗ (M × (S × L) → W)}[
          Malleable.wins c.base H k (botTreeMask c chal a)] := by
      have key := prEvent_bind_le_combo2 ($ᵗ (M × (S × L) → W))
        (fun chal => do
          let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
          let r := idealEpochs c act sched H k ss μs rows
          pure (badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r))
        (fun chal => do
          let s ← $ᵗ S; let j ← $ᵗ (Fin B); let μ ← $ᵗ L; let row ← $ᵗ (L → W)
          let simT ← sim (c.base.pk k)
          pure (∃ o ∈ c.simOut H k simT,
            badHMaskFreshEv c H chal k a
              (some (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2))))
        (fun chal => do
          let s ← $ᵗ S; let j ← $ᵗ (Fin (EpochSchedule.tailWidth B T))
          let μ ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)
          pure (∃ o ∈ c.simOut H k simT,
            badHMaskFreshEv c H chal k a
              (some (s, act (idxTail j) μ, μ, o.1, Function.update row (act (idxTail j) μ) o.2))))
        (fun chal => pure (Malleable.wins c.base H k (botTreeMask c chal a)))
        (C * Γ)
        (fun chal _ => by
          set P1 := Pr{let s ← $ᵗ S; let j ← $ᵗ (Fin B); let μ ← $ᵗ L; let row ← $ᵗ (L → W)
                       let simT ← sim (c.base.pk k)}[
            ∃ o ∈ c.simOut H k simT,
              badHMaskFreshEv c H chal k a
                (some (s, act (idx j) μ, μ, o.1, Function.update row (act (idx j) μ) o.2))]
          set P2 := Pr{let s ← $ᵗ S; let j ← $ᵗ (Fin (EpochSchedule.tailWidth B T))
                       let μ ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)}[
            ∃ o ∈ c.simOut H k simT,
              badHMaskFreshEv c H chal k a
                (some (s, act (idxTail j) μ, μ, o.1, Function.update row (act (idxTail j) μ) o.2))]
          have he := epochRoundsDominated_of_perEpoch c act hact sched Γ C H k
            (badHMaskFreshEv c H chal k a) (P1 + P2)
            (prEvent (pure (Malleable.wins c.base H k (botTreeMask c chal a)) : ProbComp Prop))
            (fun hnone => by
              have hbm : badHMask c (sched := sched) H chal k a none :=
                ((badHMaskFreshEv_iff c (sched := sched) H chal k a none).mp hnone).1
              simp [wins_botTreeMask c H k chal a hbm])
            (fun e => by
              rcases capped_epoch_size_cases hB idx T e with hfull | htail
              · have hcast : ∀ s μ row,
                    (∃ j lt g w, evalEpochList c act (sched.index e) H k μ row = some (j, lt, g, w) ∧
                      badHMaskFreshEv c H chal k a (some (s, lt, μ, g, row))) ↔
                    (∃ j lt g w, evalEpochList c act idx H k μ row = some (j, lt, g, w) ∧
                      badHMaskFreshEv c H chal k a (some (s, lt, μ, g, row))) :=
                  fun s μ row => evalEpochList_exists_of_cast c act hfull (sched.index e) idx
                    (fun j => by
                      change idx (Fin.castLE (Nat.min_le_left B (T - e.val * B)) j) =
                        idx (j.cast hfull)
                      exact congrArg idx (Fin.ext rfl))
                    H k μ row
                    (fun lt g _ => badHMaskFreshEv c H chal k a (some (s, lt, μ, g, row)))
                simp_rw [hcast]
                rw [hfull]
                refine (epochJointDominatedMask c act idx sim Γ C H k
                  (fun x => badHMaskFreshEv c H chal k a (some x)) hk hΓ (hratio H k hk)).trans ?_
                gcongr
                exact le_self_add
              · have hcast : ∀ s μ row,
                    (∃ j lt g w, evalEpochList c act (sched.index e) H k μ row = some (j, lt, g, w) ∧
                      badHMaskFreshEv c H chal k a (some (s, lt, μ, g, row))) ↔
                    (∃ j lt g w, evalEpochList c act idxTail H k μ row = some (j, lt, g, w) ∧
                      badHMaskFreshEv c H chal k a (some (s, lt, μ, g, row))) :=
                  fun s μ row => evalEpochList_exists_of_cast c act htail (sched.index e) idxTail
                    (fun j => by
                      change idx (Fin.castLE (Nat.min_le_left B (T - e.val * B)) j) =
                        idx (Fin.castLE (EpochSchedule.tailWidth_le hB T) (j.cast htail))
                      exact congrArg idx (Fin.ext rfl))
                    H k μ row (fun lt g _ => badHMaskFreshEv c H chal k a (some (s, lt, μ, g, row)))
                simp_rw [hcast]
                rw [htail]
                have hrtail : ratioOKENN (EpochSchedule.tailWidth B T) (successProb c H k) C :=
                  epochRatioBound_mono_width c (EpochSchedule.tailWidth B T) B C
                    (EpochSchedule.tailWidth_le hB T) hratio H k hk
                refine (epochJointDominatedMask c act idxTail sim Γ C H k
                  (fun x => badHMaskFreshEv c H chal k a (some x)) hk hΓ hrtail).trans ?_
                gcongr
                exact le_add_self)
          simp only [prEvent_norm]
          refine le_trans ?_ he
          refine prEvent_bind_mono' _ _ _ fun ss _ => prEvent_bind_mono' _ _ _ fun μs _ =>
            prEvent_mono _ _ _ fun rows hr => (badHMaskFreshEv_iff c H chal k a _).mpr hr)
      simpa only [prEvent_norm] using key
    refine hstep.trans ?_
    gcongr
    · exact swapSlice_simTreeMask_le c act idx sim Γ H k a hk hΓ
    · exact swapSlice_simTreeMask_le c act idxTail sim Γ H k a hk hΓ
  have htop := prEvent_bind_le_combo2 ($ᵗ (X → V))
    (fun H => do
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
      let r := idealEpochs c act sched H k ss μs rows
      pure (badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r))
    (fun H => do
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      let s ← $ᵗ S; let j ← $ᵗ (Fin B); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)
      pure (Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)))
    (fun H => do
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      let s ← $ᵗ S; let j ← $ᵗ (Fin (EpochSchedule.tailWidth B T))
      let μ ← $ᵗ L; let simT ← sim (c.base.pk k)
      pure (Malleable.wins c.base H k (simTreeMask c chal s (act (idxTail j) μ) μ simT a)))
    (fun H => do
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      pure (Malleable.wins c.base H k (botTreeMask c chal a)))
    (C * Γ)
    (fun H _ => by
      have hk_step := prEvent_bind_le_combo2 (c.base.keygen H)
        (fun k => do
          let a ← adv (c.base.pk k)
          let chal ← $ᵗ (M × (S × L) → W)
          let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
          let r := idealEpochs c act sched H k ss μs rows
          pure (badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r))
        (fun k => do
          let a ← adv (c.base.pk k)
          let chal ← $ᵗ (M × (S × L) → W)
          let s ← $ᵗ S; let j ← $ᵗ (Fin B); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)
          pure (Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)))
        (fun k => do
          let a ← adv (c.base.pk k)
          let chal ← $ᵗ (M × (S × L) → W)
          let s ← $ᵗ S; let j ← $ᵗ (Fin (EpochSchedule.tailWidth B T))
          let μ ← $ᵗ L; let simT ← sim (c.base.pk k)
          pure (Malleable.wins c.base H k (simTreeMask c chal s (act (idxTail j) μ) μ simT a)))
        (fun k => do
          let a ← adv (c.base.pk k)
          let chal ← $ᵗ (M × (S × L) → W)
          pure (Malleable.wins c.base H k (botTreeMask c chal a)))
        (C * Γ)
        (fun k hk => by
          have ha_step := prEvent_bind_le_combo2 (adv (c.base.pk k))
            (fun a => do
              let chal ← $ᵗ (M × (S × L) → W)
              let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
              let r := idealEpochs c act sched H k ss μs rows
              pure (badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r))
            (fun a => do
              let chal ← $ᵗ (M × (S × L) → W)
              let s ← $ᵗ S; let j ← $ᵗ (Fin B); let μ ← $ᵗ L; let simT ← sim (c.base.pk k)
              pure (Malleable.wins c.base H k (simTreeMask c chal s (act (idx j) μ) μ simT a)))
            (fun a => do
              let chal ← $ᵗ (M × (S × L) → W)
              let s ← $ᵗ S; let j ← $ᵗ (Fin (EpochSchedule.tailWidth B T))
              let μ ← $ᵗ L; let simT ← sim (c.base.pk k)
              pure (Malleable.wins c.base H k (simTreeMask c chal s (act (idxTail j) μ) μ simT a)))
            (fun a => do
              let chal ← $ᵗ (M × (S × L) → W)
              pure (Malleable.wins c.base H k (botTreeMask c chal a)))
            (C * Γ)
            (fun a _ => by simpa only [prEvent_norm] using hbind H k hk a)
          simpa only [prEvent_norm] using ha_step)
      simpa only [prEvent_norm] using hk_step)
  simpa only [prEvent_norm] using htop

end Step2Endpoints

end Introspection.Script.TwoLevel
