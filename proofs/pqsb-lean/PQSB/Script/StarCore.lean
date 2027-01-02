/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Reusable operational semantics and soundness building blocks for star-topology SegWit v0
PQSB locks (`tags-80-v2`, `tags-88-v2`, and `tags-87`):

* `OP_CHECKMULTISIGVERIFY` step characterization (`step_checkmultisigverify_iff`, with BIP-147
  `NULLDUMMY`, `MAX_MULTISIG_KEYS = 20`, and `1 + nk` consensus op counting) and exact lockstep
  verification (`checkMultisigLoop_eq_len_iff` when `sigs.length = keys.length`).
* `OP_IF` / `OP_ELSE` / `OP_ENDIF` dual-bank push characterization (`runs_dualBankIfElse_iff`)
  over consensus `Core.lean` semantics, together with the SegWit v0 `MINIMALIF` standardness
  predicate (`isMinimalIf`).
* Leading owner signature check (`starOwnerPrefix`, `runs_starOwnerPrefix_iff`).
* Trailing truthy pad + SegWit v0 `CLEANSTACK` characterization (`runs_pad_cleanstack_iff`,
  `castToBool_eq_true_of_not_script_false`).
* General Star Hub (`starHub`) and **`cmsv_cleanstack_forces_m_eq_n`**, proving that `CLEANSTACK`
  forces the witness-supplied multisig threshold `m` to equal the script-fixed key count `n`,
  enforcing every single `(sig, pub)` check in lockstep.
* `OP_SIZE OP_PICK` star-gate extraction (`starSizePickCheck`, `starGate`, `runs_starGate_iff`)
  and **DER dead-zone `[64..=73]` exclusion** (`starSizePick_dead_zone_excluded`,
  `starSizePick_dead_zone_excluded_of_pkSet`).
-/
module

public import PQSB.Script.Segwit
public import PQSB.Script.Tag113Ops

@[expose] public section

namespace PQSB.Script

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

/-! ### `popN` and `OP_CHECKMULTISIGVERIFY` operational semantics -/

theorem popN_eq_some_iff {n : ℕ} {s : Stack} {xs rest : List ByteArray} :
    popN n s = some (xs, rest) ↔ xs.length = n ∧ s = xs ++ rest := by
  unfold popN
  constructor
  · intro h
    by_cases hle : n ≤ s.length
    · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [hle], (List.take_append_drop n s).symm⟩
    · simp [hle] at h
  · rintro ⟨rfl, rfl⟩
    simp

/-- When the signature list and public-key list have equal length, `checkMultisigLoop`
returns `some true` if and only if every pair `(sigs[i], keys[i])` passes `checkSig`
in exact 1-to-1 lockstep (no key may be skipped). -/
theorem checkMultisigLoop_eq_len_iff {sc : ByteArray} {sigs keys : List ByteArray}
    (hlen : sigs.length = keys.length) :
    checkMultisigLoop ops ver sc sigs keys = some true ↔
      ∀ (i : ℕ) (hi : i < sigs.length),
        checkSig ops ver sc (sigs[i]'hi) (keys[i]'(by omega)) = some true := by
  induction sigs generalizing keys with
  | nil =>
    cases keys with
    | nil => simp [checkMultisigLoop]
    | cons _ _ => simp at hlen
  | cons sig restSigs ih =>
    cases keys with
    | nil => simp at hlen
    | cons pub restKeys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      unfold checkMultisigLoop
      simp only [bind, Option.bind]
      constructor
      · intro h
        cases hc : checkSig ops ver sc sig pub with
        | none => simp [hc] at h
        | some ok =>
          simp only [hc] at h
          cases ok with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at h
            have hle : restKeys.length < restSigs.length + 1 := by omega
            simp [hle] at h
          | true =>
            have hngt : ¬ (restSigs.length > restKeys.length) := by omega
            simp only [↓reduceIte, hngt] at h
            have hrest := (ih hlen).mp h
            intro i hi
            cases i with
            | zero => exact hc
            | succ j =>
              have hj : j < restSigs.length := by simpa using hi
              exact hrest j hj
      · intro hall
        have h0 : checkSig ops ver sc sig pub = some true := hall 0 (by simp)
        have hrest : ∀ (j : ℕ) (hj : j < restSigs.length),
            checkSig ops ver sc (restSigs[j]'hj) (restKeys[j]'(by omega)) = some true :=
          fun j hj => hall (j + 1) (by simp; omega)
        have hngt : ¬ (restSigs.length > restKeys.length) := by omega
        simp only [h0, ↓reduceIte, hngt]
        exact (ih hlen).mpr hrest

/-- Exact single-step characterization of `OP_CHECKMULTISIGVERIFY` (`0xaf`): enforces
`nk ≤ MAX_MULTISIG_KEYS`, `n + 1 + nk ≤ MAX_OPS`, `0 ≤ ns ≤ nk`, BIP-147 `NULLDUMMY`
(`dummy.size = 0`), and `checkMultisigLoop = some true`. -/
theorem step_checkmultisigverify_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_CHECKMULTISIGVERIFY) = some st' ↔
      ∃ nkBytes s1, ∃ nk : ℕ, ∃ keys nsBytes s3, ∃ ns : ℕ, ∃ sigs dummy rest,
        S = nkBytes :: s1 ∧
        decodeNum nkBytes = some (nk : ℤ) ∧
        nk ≤ MAX_MULTISIG_KEYS ∧
        n + 1 + nk ≤ MAX_OPS ∧
        keys.length = nk ∧
        s1 = keys ++ (nsBytes :: s3) ∧
        decodeNum nsBytes = some (ns : ℤ) ∧
        ns ≤ nk ∧
        sigs.length = ns ∧
        s3 = sigs ++ (dummy :: rest) ∧
        dummy.size = 0 ∧
        checkMultisigLoop ops ver (multisigScriptCode ver script pb sigs) sigs keys = some true ∧
        rest.length ≤ MAX_STACK ∧
        st' = mkSt rest (n + 1 + nk) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_CHECKMULTISIGVERIFY =
      match S with
      | [] => none
      | nkBytes :: s1 =>
        (decodeNum nkBytes).bind fun nkInt =>
        if !(0 ≤ nkInt && nkInt ≤ (MAX_MULTISIG_KEYS : Int)) then none
        else
          let nk := nkInt.toNat
          let nOpCount'' := n + 1 + nk
          if nOpCount'' > MAX_OPS then none
          else
            (popN nk s1).bind fun (keys, s2) =>
            match s2 with
            | [] => none
            | nsBytes :: s3 =>
              (decodeNum nsBytes).bind fun nsInt =>
              if !(0 ≤ nsInt && nsInt ≤ nkInt) then none
              else
                let ns := nsInt.toNat
                (popN ns s3).bind fun (sigs, s4) =>
                match s4 with
                | [] => none
                | dummy :: rest =>
                  if dummy.size != 0 then none
                  else
                    let sc := multisigScriptCode ver script pb sigs
                    (checkMultisigLoop ops ver sc sigs keys).bind fun ok =>
                    if ok then some (mkSt rest nOpCount'' (pc + 1) pb) else none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn1, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨nkBytes, s1⟩
    · simp at hev
    simp only [Option.bind_eq_some_iff] at hev
    obtain ⟨nkInt, hnkInt, hev⟩ := hev
    by_cases hnk_ok : (0 ≤ nkInt && nkInt ≤ (MAX_MULTISIG_KEYS : Int)) = true
    · simp only [hnk_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev
      have hnk_ge0 : 0 ≤ nkInt := of_decide_eq_true (Bool.and_eq_true_iff.mp hnk_ok).1
      have hnk_le : nkInt ≤ (MAX_MULTISIG_KEYS : Int) :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp hnk_ok).2
      set nk := nkInt.toNat
      have hnk_cast : (nk : ℤ) = nkInt := Int.toNat_of_nonneg hnk_ge0
      by_cases hops : n + 1 + nk > MAX_OPS
      · simp [hops] at hev
      · simp only [hops, ↓reduceIte, Option.bind_eq_some_iff] at hev
        obtain ⟨⟨keys, s2⟩, hpopK, hev⟩ := hev
        obtain ⟨hkeys_len, hs1_eq⟩ := popN_eq_some_iff.mp hpopK
        rcases s2 with _ | ⟨nsBytes, s3⟩
        · simp at hev
        simp only [Option.bind_eq_some_iff] at hev
        obtain ⟨nsInt, hnsInt, hev⟩ := hev
        by_cases hns_ok : (0 ≤ nsInt && nsInt ≤ nkInt) = true
        · simp only [hns_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.bind_eq_some_iff] at hev
          have hns_ge0 : 0 ≤ nsInt := of_decide_eq_true (Bool.and_eq_true_iff.mp hns_ok).1
          have hns_le : nsInt ≤ nkInt := of_decide_eq_true (Bool.and_eq_true_iff.mp hns_ok).2
          set ns := nsInt.toNat
          have hns_cast : (ns : ℤ) = nsInt := Int.toNat_of_nonneg hns_ge0
          obtain ⟨⟨sigs, s4⟩, hpopS, hev⟩ := hev
          obtain ⟨hsigs_len, hs3_eq⟩ := popN_eq_some_iff.mp hpopS
          rcases s4 with _ | ⟨dummy, rest⟩
          · simp at hev
          by_cases hdummy : (dummy.size != 0) = true
          · simp [hdummy] at hev
          · simp only [hdummy, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hev
            obtain ⟨ok, hloop, hev⟩ := hev
            cases ok
            · simp at hev
            simp only [↓reduceIte, Option.some.injEq] at hev
            subst hev
            exact ⟨nkBytes, s1, nk, keys, nsBytes, s3, ns, sigs, dummy, rest,
              rfl, by rw [hnk_cast]; exact hnkInt, by omega, by omega, hkeys_len, hs1_eq,
              by rw [hns_cast]; exact hnsInt, by omega, hsigs_len, hs3_eq,
              by simpa using hdummy, hloop, by simpa using hlen, rfl⟩
        · simp [hns_ok] at hev
    · simp [hnk_ok] at hev
  · rintro ⟨nkBytes, s1, nk, keys, nsBytes, s3, ns, sigs, dummy, rest,
      rfl, hnk, hnk_max, hops, hkeys_len, hs1_eq, hns, hns_le, hsigs_len, hs3_eq,
      hdummy, hloop, hlen, rfl⟩
    refine ⟨by omega, mkSt rest (n + 1 + nk) (pc + 1) pb, ?_, by simpa using hlen, rfl⟩
    have hops' : ¬ (n + 1 + nk > MAX_OPS) := by omega
    have hpopK : popN nk s1 = some (keys, nsBytes :: s3) :=
      popN_eq_some_iff.mpr ⟨hkeys_len, hs1_eq⟩
    have hpopS : popN ns s3 = some (sigs, dummy :: rest) :=
      popN_eq_some_iff.mpr ⟨hsigs_len, hs3_eq⟩
    have hdummy_nil : dummy = ByteArray.empty :=
      byteArray_eq_of_data_eq (List.eq_nil_of_length_eq_zero
        (by simpa [byteArray_data_toList_length] using hdummy))
    simp [hnk, hops', hpopK, hns, hpopS, hloop, hnk_max, hns_le, hdummy_nil]

/-! ### `OP_IF` / `OP_ELSE` / `OP_ENDIF` and `MINIMALIF` -/

/-- A machine state with empty alt stack and explicit conditional stack `ifs`. -/
abbrev mkStIf (S : Stack) (ifs : List Bool) (n pc pb : ℕ) : ExecState :=
  { stack := S, altStack := [], ifStack := ifs, nOpCount := n, pc := pc, pbegincodehash := pb }

theorem mkStIf_nil (S : Stack) (n pc pb : ℕ) : mkStIf S [] n pc pb = mkSt S n pc pb := rfl

/-- SegWit v0 `MINIMALIF` standardness predicate (`SCRIPT_VERIFY_MINIMALIF`): only empty byte
array `""` (`false`) or single byte `0x01` (`true`). Consensus `Core.lean` uses `castToBool`
without requiring `isMinimalIf`; soundness holds for all consensus inputs while completeness
constructs `isMinimalIf` witnesses. -/
def isMinimalIf (b : ByteArray) : Bool :=
  b.size == 0 || b == ByteArray.mk #[0x01]

theorem isMinimalIf_empty : isMinimalIf ByteArray.empty = true := rfl
theorem isMinimalIf_one : isMinimalIf (ByteArray.mk #[0x01]) = true := rfl

theorem isMinimalIf_iff {b : ByteArray} :
    isMinimalIf b = true ↔ b = ByteArray.empty ∨ b = ByteArray.mk #[0x01] := by
  unfold isMinimalIf
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h0 | h1)
    · left
      apply byteArray_eq_of_data_eq
      have : b.data.toList.length = 0 := by simpa [byteArray_data_toList_length] using h0
      exact List.eq_nil_of_length_eq_zero this
    · exact Or.inr h1
  · rintro (rfl | rfl) <;> simp [ByteArray.size]

theorem castToBool_of_isMinimalIf {b : ByteArray} (hm : isMinimalIf b = true) :
    (castToBool b = true ↔ b = ByteArray.mk #[0x01]) ∧
    (castToBool b = false ↔ b = ByteArray.empty) := by
  rcases isMinimalIf_iff.mp hm with rfl | rfl <;> decide

/-- Single-step characterization of `OP_IF` from top-level (`ifStack = []`). -/
theorem step_if_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_IF) = some st' ↔
      ∃ x R, S = x :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length ≤ MAX_STACK ∧
        st' = mkStIf R [castToBool x] (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_IF =
      match S with
      | [] => none
      | x :: rest => some (mkStIf rest [castToBool x] (n + 1) (pc + 1) pb) := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x, R⟩ <;> simp at hev
    subst hev
    exact ⟨x, R, rfl, hn, by simpa using hlen, rfl⟩
  · rintro ⟨x, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkStIf R [castToBool x] (n + 1) (pc + 1) pb, rfl, by simpa using hlen, rfl⟩

/-- Single-step characterization of `OP_ELSE` inside a single conditional frame `ifStack = [b]`. -/
theorem step_else_iff {S : Stack} {b : Bool} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkStIf S [b] n pc pb) (opItem OP_ELSE) = some st' ↔
      n + 1 ≤ MAX_OPS ∧ S.length ≤ MAX_STACK ∧
        st' = mkStIf S [!b] (n + 1) (pc + 1) pb := by
  cases b
  · constructor
    · intro h
      unfold evalStep evalStepCore at h
      simp only [bind, Option.bind, ExecState.fExec, List.all_cons, List.all_nil, id_eq,
        Bool.and_true, Bool.not_false, ↓reduceIte,
        show (OP_ELSE > 0x60) by decide,
        show isDisabledOpcode OP_ELSE = false by decide,
        show (OP_ELSE == OP_VERIF || OP_ELSE == OP_VERNOTIF) = false by decide,
        show (OP_ELSE == OP_IF || OP_ELSE == OP_NOTIF) = false by decide,
        show (OP_ELSE == OP_ELSE) = true by decide,
        Bool.false_eq_true] at h
      by_cases hn : n + 1 > MAX_OPS
      · simp [hn] at h
      · simp only [hn, ↓reduceIte, List.length_nil, Nat.add_zero,
          Option.ite_none_left_eq_some, Option.some.injEq, not_lt] at h
        exact ⟨by omega, h.1, h.2.symm⟩
    · rintro ⟨hn, hlen, rfl⟩
      have hn' : ¬ (n + 1 > MAX_OPS) := by omega
      unfold evalStep evalStepCore
      simp [bind, Option.bind, ExecState.fExec, hn', hlen,
        show (OP_ELSE > 0x60) by decide,
        show isDisabledOpcode OP_ELSE = false by decide,
        show (OP_ELSE == OP_VERIF || OP_ELSE == OP_VERNOTIF) = false by decide,
        show (OP_ELSE == OP_IF || OP_ELSE == OP_NOTIF) = false by decide]
  · constructor
    · intro h
      unfold evalStep evalStepCore at h
      simp only [bind, Option.bind, ExecState.fExec, List.all_cons, List.all_nil, id_eq,
        Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (OP_ELSE > 0x60) by decide,
        show isDisabledOpcode OP_ELSE = false by decide,
        show (OP_ELSE == OP_VERIF || OP_ELSE == OP_VERNOTIF) = false by decide] at h
      by_cases hn : n + 1 > MAX_OPS
      · simp [hn] at h
      · simp only [hn, ↓reduceIte] at h
        have hex : evalExecOp ops ver script (mkStIf S [true] (n + 1) (pc + 1) pb) OP_ELSE =
            some (mkStIf S [false] (n + 1) (pc + 1) pb) := rfl
        rw [hex] at h
        simp only [List.length_nil, Nat.add_zero, Option.ite_none_left_eq_some,
          Option.some.injEq, not_lt] at h
        exact ⟨by omega, h.1, h.2.symm⟩
    · rintro ⟨hn, hlen, rfl⟩
      have hn' : ¬ (n + 1 > MAX_OPS) := by omega
      have hex : evalExecOp ops ver script (mkStIf S [true] (n + 1) (pc + 1) pb) OP_ELSE =
          some (mkStIf S [false] (n + 1) (pc + 1) pb) := rfl
      unfold evalStep evalStepCore
      simp [bind, Option.bind, ExecState.fExec, hn', hlen, hex,
        show (OP_ELSE > 0x60) by decide,
        show isDisabledOpcode OP_ELSE = false by decide,
        show (OP_ELSE == OP_VERIF || OP_ELSE == OP_VERNOTIF) = false by decide]

/-- Single-step characterization of `OP_ENDIF` closing a single conditional frame `ifStack = [b]`. -/
theorem step_endif_iff {S : Stack} {b : Bool} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkStIf S [b] n pc pb) (opItem OP_ENDIF) = some st' ↔
      n + 1 ≤ MAX_OPS ∧ S.length ≤ MAX_STACK ∧
        st' = mkSt S (n + 1) (pc + 1) pb := by
  cases b
  · constructor
    · intro h
      unfold evalStep evalStepCore at h
      simp only [bind, Option.bind, ExecState.fExec, List.all_cons, List.all_nil, id_eq,
        Bool.and_true, Bool.not_false, ↓reduceIte,
        show (OP_ENDIF > 0x60) by decide,
        show isDisabledOpcode OP_ENDIF = false by decide,
        show (OP_ENDIF == OP_VERIF || OP_ENDIF == OP_VERNOTIF) = false by decide,
        show (OP_ENDIF == OP_IF || OP_ENDIF == OP_NOTIF) = false by decide,
        show (OP_ENDIF == OP_ELSE) = false by decide,
        show (OP_ENDIF == OP_ENDIF) = true by decide,
        Bool.false_eq_true] at h
      by_cases hn : n + 1 > MAX_OPS
      · simp [hn] at h
      · simp only [hn, ↓reduceIte, List.length_nil, Nat.add_zero,
          Option.ite_none_left_eq_some, Option.some.injEq, not_lt] at h
        exact ⟨by omega, h.1, h.2.symm⟩
    · rintro ⟨hn, hlen, rfl⟩
      have hn' : ¬ (n + 1 > MAX_OPS) := by omega
      unfold evalStep evalStepCore
      simp [bind, Option.bind, ExecState.fExec, hn', hlen,
        show (OP_ENDIF > 0x60) by decide,
        show isDisabledOpcode OP_ENDIF = false by decide,
        show (OP_ENDIF == OP_VERIF || OP_ENDIF == OP_VERNOTIF) = false by decide,
        show (OP_ENDIF == OP_IF || OP_ENDIF == OP_NOTIF) = false by decide,
        show (OP_ENDIF == OP_ELSE) = false by decide]
  · constructor
    · intro h
      unfold evalStep evalStepCore at h
      simp only [bind, Option.bind, ExecState.fExec, List.all_cons, List.all_nil, id_eq,
        Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (OP_ENDIF > 0x60) by decide,
        show isDisabledOpcode OP_ENDIF = false by decide,
        show (OP_ENDIF == OP_VERIF || OP_ENDIF == OP_VERNOTIF) = false by decide] at h
      by_cases hn : n + 1 > MAX_OPS
      · simp [hn] at h
      · simp only [hn, ↓reduceIte] at h
        have hex : evalExecOp ops ver script (mkStIf S [true] (n + 1) (pc + 1) pb) OP_ENDIF =
            some (mkSt S (n + 1) (pc + 1) pb) := rfl
        rw [hex] at h
        simp only [List.length_nil, Nat.add_zero, Option.ite_none_left_eq_some,
          Option.some.injEq, not_lt] at h
        exact ⟨by omega, h.1, h.2.symm⟩
    · rintro ⟨hn, hlen, rfl⟩
      have hn' : ¬ (n + 1 > MAX_OPS) := by omega
      have hex : evalExecOp ops ver script (mkStIf S [true] (n + 1) (pc + 1) pb) OP_ENDIF =
          some (mkSt S (n + 1) (pc + 1) pb) := rfl
      unfold evalStep evalStepCore
      simp [bind, Option.bind, ExecState.fExec, hn', hlen, hex,
        show (OP_ENDIF > 0x60) by decide,
        show isDisabledOpcode OP_ENDIF = false by decide,
        show (OP_ENDIF == OP_VERIF || OP_ENDIF == OP_VERNOTIF) = false by decide]

/-- Data push (`op ≤ 0x4e`) inside an executing branch `ifStack = [true]`. -/
theorem step_push_ifTrue_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    {op : UInt8} (hop : op ≤ 0x4e) {data : ByteArray} {len : ℕ} :
    evalStep ops ver script (mkStIf S [true] n pc pb)
        { opcode := op, pushData := some data, rawLen := len } = some st' ↔
      data.size ≤ MAX_PUSH ∧ n ≤ MAX_OPS ∧ S.length + 1 ≤ MAX_STACK ∧
        st' = mkStIf (data :: S) [true] n (pc + len) pb := by
  have hnotgt : ¬ (op > 0x60) := by
    have : op.toNat ≤ 0x4e := hop; change ¬ (0x60 < op.toNat); omega
  have hnotdis : isDisabledOpcode op = false := by
    have hall : ∀ x : UInt8, x ≤ 0x4e → isDisabledOpcode x = false := by decide
    exact hall op hop
  have hnotver : (op == OP_VERIF || op == OP_VERNOTIF) = false := by
    have hall : ∀ x : UInt8, x ≤ 0x4e → (x == OP_VERIF || x == OP_VERNOTIF) = false := by decide
    exact hall op hop
  constructor
  · intro h
    unfold evalStep evalStepCore at h
    simp only [bind, Option.bind, ExecState.fExec, List.all_cons, List.all_nil, id_eq,
      Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hnotgt, hnotdis, hnotver] at h
    by_cases h1 : data.size > MAX_PUSH
    · simp [h1] at h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : n > MAX_OPS
      · simp [h2] at h
      · simp only [h2, ↓reduceIte, List.length_cons, List.length_nil, Nat.add_zero,
          Option.ite_none_left_eq_some, Option.some.injEq, not_lt] at h
        exact ⟨by omega, by omega, h.1, h.2.symm⟩
  · rintro ⟨h1, h2, h3, rfl⟩
    have h1' : ¬ (data.size > MAX_PUSH) := by omega
    have h2' : ¬ (n > MAX_OPS) := by omega
    unfold evalStep evalStepCore
    simp [bind, Option.bind, ExecState.fExec, hnotgt, hnotdis, hnotver, h1', h2']
    omega

/-- Data push (`op ≤ 0x4e`) inside a skipped branch `ifStack = [false]`: validates push size
and stack/op bounds without pushing onto the stack. -/
theorem step_push_ifFalse_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    {op : UInt8} (hop : op ≤ 0x4e) {data : ByteArray} {len : ℕ} :
    evalStep ops ver script (mkStIf S [false] n pc pb)
        { opcode := op, pushData := some data, rawLen := len } = some st' ↔
      data.size ≤ MAX_PUSH ∧ n ≤ MAX_OPS ∧ S.length ≤ MAX_STACK ∧
        st' = mkStIf S [false] n (pc + len) pb := by
  have hnotgt : ¬ (op > 0x60) := by
    have : op.toNat ≤ 0x4e := hop; change ¬ (0x60 < op.toNat); omega
  have hnotdis : isDisabledOpcode op = false := by
    have hall : ∀ x : UInt8, x ≤ 0x4e → isDisabledOpcode x = false := by decide
    exact hall op hop
  have hnotver : (op == OP_VERIF || op == OP_VERNOTIF) = false := by
    have hall : ∀ x : UInt8, x ≤ 0x4e → (x == OP_VERIF || x == OP_VERNOTIF) = false := by decide
    exact hall op hop
  have hnotif : (op == OP_IF || op == OP_NOTIF) = false := by
    have hall : ∀ x : UInt8, x ≤ 0x4e → (x == OP_IF || x == OP_NOTIF) = false := by decide
    exact hall op hop
  have hnotelse : (op == OP_ELSE) = false := by
    have hall : ∀ x : UInt8, x ≤ 0x4e → (x == OP_ELSE) = false := by decide
    exact hall op hop
  have hnotendif : (op == OP_ENDIF) = false := by
    have hall : ∀ x : UInt8, x ≤ 0x4e → (x == OP_ENDIF) = false := by decide
    exact hall op hop
  constructor
  · intro h
    unfold evalStep evalStepCore at h
    simp only [bind, Option.bind, ExecState.fExec, List.all_cons, List.all_nil, id_eq,
      Bool.and_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      hnotgt, hnotdis, hnotver, hnotif, hnotelse, hnotendif] at h
    by_cases h1 : data.size > MAX_PUSH
    · simp [h1] at h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : n > MAX_OPS
      · simp [h2] at h
      · simp only [h2, ↓reduceIte, List.length_nil, Nat.add_zero,
          Option.ite_none_left_eq_some, Option.some.injEq, not_lt] at h
        exact ⟨by omega, by omega, h.1, h.2.symm⟩
  · rintro ⟨h1, h2, h3, rfl⟩
    have h1' : ¬ (data.size > MAX_PUSH) := by omega
    have h2' : ¬ (n > MAX_OPS) := by omega
    unfold evalStep evalStepCore
    simp [bind, Option.bind, ExecState.fExec, hnotgt, hnotdis, hnotver, hnotif, hnotelse,
      hnotendif, h1', h2', h3]

/-- Running a list of data pushes inside `ifStack = [true]`. -/
theorem runs_pushes_ifTrue_iff {bs : List ByteArray} (hbs : ∀ b ∈ bs, b.size ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hne : bs ≠ [] ∨ (n ≤ MAX_OPS ∧ S.length ≤ MAX_STACK)) :
    Runs ops ver script (concatBytes (bs.map encodePush)) (mkStIf S [true] n pc pb) st' ↔
      n ≤ MAX_OPS ∧ S.length + bs.length ≤ MAX_STACK ∧
        st' = mkStIf (bs.reverse ++ S) [true] n
          (pc + (concatBytes (bs.map encodePush)).size) pb := by
  induction bs generalizing S pc with
  | nil =>
    rw [List.map_nil, concatBytes_nil, runs_empty_iff]
    simp only [List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append,
      ByteArray.size_empty, ne_eq, not_true_eq_false, false_or] at hne ⊢
    constructor
    · intro h; exact ⟨hne.1, hne.2, h⟩
    · rintro ⟨-, -, h⟩; exact h
  | cons b bs ih =>
    have hb : b.size ≤ MAX_PUSH := hbs b (by simp)
    have hpar_rest : Parses (concatBytes (bs.map encodePush)) := by
      apply parses_concatBytes
      intro s hs
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hs
      exact parses_push (hbs b' (by simp [hb']))
    rw [List.map_cons, concatBytes_cons, Runs.append_iff (parses_push hb) hpar_rest]
    obtain ⟨op, hop, hp⟩ := parseScript_encodePush hb
    have hstep : ∀ st1, Runs ops ver script (encodePush b) (mkStIf S [true] n pc pb) st1 ↔
        n ≤ MAX_OPS ∧ S.length + 1 ≤ MAX_STACK ∧
          st1 = mkStIf (b :: S) [true] n (pc + (encodePush b).size) pb := by
      intro st1
      rw [runs_iff_of_parse hp, evalOps_cons, Option.bind_eq_some_iff]
      simp only [evalOps_nil, Option.some.injEq, step_push_ifTrue_iff hop]
      constructor
      · rintro ⟨_, ⟨-, h2, h3, rfl⟩, rfl⟩; exact ⟨h2, h3, rfl⟩
      · rintro ⟨h2, h3, rfl⟩; exact ⟨_, ⟨hb, h2, h3, rfl⟩, rfl⟩
    constructor
    · rintro ⟨st1, h1, h2⟩
      obtain ⟨hn, hlen1, rfl⟩ := (hstep st1).mp h1
      have h2' := (ih (fun b' hb' => hbs b' (by simp [hb']))
        (Or.inr ⟨hn, by simp; omega⟩)).mp h2
      obtain ⟨-, hlen2, rfl⟩ := h2'
      refine ⟨hn, by simp at hlen2 ⊢; omega, ?_⟩
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
        ByteArray.size_append, Nat.add_assoc]
    · rintro ⟨hn, hlen, rfl⟩
      refine ⟨mkStIf (b :: S) [true] n (pc + (encodePush b).size) pb,
        (hstep _).mpr ⟨hn, by simp at hlen ⊢; omega, rfl⟩, ?_⟩
      apply (ih (fun b' hb' => hbs b' (by simp [hb'])) (Or.inr ⟨hn, by simp at hlen ⊢; omega⟩)).mpr
      refine ⟨hn, by simp at hlen ⊢; omega, ?_⟩
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
        ByteArray.size_append, Nat.add_assoc]

/-- Running a list of data pushes inside a skipped branch `ifStack = [false]`. -/
theorem runs_pushes_ifFalse_iff {bs : List ByteArray} (hbs : ∀ b ∈ bs, b.size ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hne : bs ≠ [] ∨ (n ≤ MAX_OPS ∧ S.length ≤ MAX_STACK)) :
    Runs ops ver script (concatBytes (bs.map encodePush)) (mkStIf S [false] n pc pb) st' ↔
      n ≤ MAX_OPS ∧ S.length ≤ MAX_STACK ∧
        st' = mkStIf S [false] n (pc + (concatBytes (bs.map encodePush)).size) pb := by
  induction bs generalizing pc with
  | nil =>
    rw [List.map_nil, concatBytes_nil, runs_empty_iff]
    simp only [ByteArray.size_empty, Nat.add_zero, ne_eq, not_true_eq_false, false_or] at hne ⊢
    constructor
    · intro h; exact ⟨hne.1, hne.2, h⟩
    · rintro ⟨-, -, h⟩; exact h
  | cons b bs ih =>
    have hb : b.size ≤ MAX_PUSH := hbs b (by simp)
    have hpar_rest : Parses (concatBytes (bs.map encodePush)) := by
      apply parses_concatBytes
      intro s hs
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hs
      exact parses_push (hbs b' (by simp [hb']))
    rw [List.map_cons, concatBytes_cons, Runs.append_iff (parses_push hb) hpar_rest]
    obtain ⟨op, hop, hp⟩ := parseScript_encodePush hb
    have hstep : ∀ st1, Runs ops ver script (encodePush b) (mkStIf S [false] n pc pb) st1 ↔
        n ≤ MAX_OPS ∧ S.length ≤ MAX_STACK ∧
          st1 = mkStIf S [false] n (pc + (encodePush b).size) pb := by
      intro st1
      rw [runs_iff_of_parse hp, evalOps_cons, Option.bind_eq_some_iff]
      simp only [evalOps_nil, Option.some.injEq, step_push_ifFalse_iff hop]
      constructor
      · rintro ⟨_, ⟨-, h2, h3, rfl⟩, rfl⟩; exact ⟨h2, h3, rfl⟩
      · rintro ⟨h2, h3, rfl⟩; exact ⟨_, ⟨hb, h2, h3, rfl⟩, rfl⟩
    constructor
    · rintro ⟨st1, h1, h2⟩
      obtain ⟨hn, hlen1, rfl⟩ := (hstep st1).mp h1
      have h2' := (ih (fun b' hb' => hbs b' (by simp [hb'])) (Or.inr ⟨hn, hlen1⟩)).mp h2
      obtain ⟨-, -, rfl⟩ := h2'
      refine ⟨hn, hlen1, ?_⟩
      simp only [ByteArray.size_append, Nat.add_assoc]
    · rintro ⟨hn, hlen, rfl⟩
      refine ⟨mkStIf S [false] n (pc + (encodePush b).size) pb,
        (hstep _).mpr ⟨hn, hlen, rfl⟩, ?_⟩
      apply (ih (fun b' hb' => hbs b' (by simp [hb'])) (Or.inr ⟨hn, hlen⟩)).mpr
      refine ⟨hn, hlen, ?_⟩
      simp only [ByteArray.size_append, Nat.add_assoc]

/-- Dual-bank conditional push segment: `OP_IF <push bs0> OP_ELSE <push bs1> OP_ENDIF`. -/
def dualBankIfElse (bs0 bs1 : List ByteArray) : ByteArray :=
  ByteArray.mk #[OP_IF] ++ concatBytes (bs0.map encodePush) ++
  ByteArray.mk #[OP_ELSE] ++ concatBytes (bs1.map encodePush) ++
  ByteArray.mk #[OP_ENDIF]

theorem dualBankIfElse_size (bs0 bs1 : List ByteArray) :
    (dualBankIfElse bs0 bs1).size =
      1 + (concatBytes (bs0.map encodePush)).size + 1 +
      (concatBytes (bs1.map encodePush)).size + 1 := by
  unfold dualBankIfElse
  simp only [ByteArray.size_append]
  rfl

theorem parses_dualBankIfElse {bs0 bs1 : List ByteArray}
    (h0 : ∀ b ∈ bs0, b.size ≤ MAX_PUSH) (h1 : ∀ b ∈ bs1, b.size ≤ MAX_PUSH) :
    Parses (dualBankIfElse bs0 bs1) := by
  have hp0 : Parses (concatBytes (bs0.map encodePush)) := by
    apply parses_concatBytes
    intro s hs; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs; exact parses_push (h0 b hb)
  have hp1 : Parses (concatBytes (bs1.map encodePush)) := by
    apply parses_concatBytes
    intro s hs; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs; exact parses_push (h1 b hb)
  unfold dualBankIfElse
  exact ((((parses_ops [OP_IF] (by decide)).append hp0).append
    (parses_ops [OP_ELSE] (by decide))).append hp1).append
    (parses_ops [OP_ENDIF] (by decide))

/-- Exact execution of `OP_IF <push bs0> OP_ELSE <push bs1> OP_ENDIF`: pops branch selector `sel`,
pushes `bs0.reverse` if `castToBool sel = true` or `bs1.reverse` if `castToBool sel = false`,
and consumes exactly 3 consensus ops (`OP_IF`, `OP_ELSE`, `OP_ENDIF`). -/
theorem runs_dualBankIfElse_iff {bs0 bs1 : List ByteArray}
    (h0 : ∀ b ∈ bs0, b.size ≤ MAX_PUSH) (h1 : ∀ b ∈ bs1, b.size ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    Runs ops ver script (dualBankIfElse bs0 bs1) (mkSt S n pc pb) st' ↔
      ∃ sel R, S = sel :: R ∧ n + 3 ≤ MAX_OPS ∧
        R.length + (if castToBool sel then bs0.length else bs1.length) ≤ MAX_STACK ∧
        st' = mkSt ((if castToBool sel then bs0.reverse else bs1.reverse) ++ R)
          (n + 3) (pc + (dualBankIfElse bs0 bs1).size) pb := by
  have hp0 : Parses (concatBytes (bs0.map encodePush)) := by
    apply parses_concatBytes
    intro s hs; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs; exact parses_push (h0 b hb)
  have hp1 : Parses (concatBytes (bs1.map encodePush)) := by
    apply parses_concatBytes
    intro s hs; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs; exact parses_push (h1 b hb)
  have hpi : Parses (ByteArray.mk #[OP_IF]) := parses_ops [OP_IF] (by decide)
  have hpe : Parses (ByteArray.mk #[OP_ELSE]) := parses_ops [OP_ELSE] (by decide)
  have hpf : Parses (ByteArray.mk #[OP_ENDIF]) := parses_ops [OP_ENDIF] (by decide)
  rw [dualBankIfElse_size]
  conv_lhs => unfold dualBankIfElse
  rw [Runs.append_iff (((hpi.append hp0).append hpe).append hp1) hpf]
  constructor
  · rintro ⟨st4, h14, h5⟩
    rw [Runs.append_iff ((hpi.append hp0).append hpe) hp1] at h14
    obtain ⟨st3, h13, h4⟩ := h14
    rw [Runs.append_iff (hpi.append hp0) hpe] at h13
    obtain ⟨st2, h12, h3⟩ := h13
    rw [Runs.append_iff hpi hp0] at h12
    obtain ⟨st1, h1s, h2⟩ := h12
    rw [runs_iff_of_parse (parse_ops [OP_IF] (by decide))] at h1s
    simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
      Option.some.injEq, exists_eq_right, step_if_iff] at h1s
    obtain ⟨sel, R, rfl, hn1, hRlen, rfl⟩ := h1s
    cases hsel : castToBool sel
    · rw [hsel] at h2
      obtain ⟨-, -, rfl⟩ := (runs_pushes_ifFalse_iff h0 (Or.inr ⟨hn1, hRlen⟩)).mp h2
      rw [runs_iff_of_parse (parse_ops [OP_ELSE] (by decide))] at h3
      simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
        Option.some.injEq, exists_eq_right, step_else_iff, Bool.not_false] at h3
      obtain ⟨hn2, -, rfl⟩ := h3
      obtain ⟨-, hlen1, rfl⟩ := (runs_pushes_ifTrue_iff h1 (Or.inr ⟨hn2, hRlen⟩)).mp h4
      rw [runs_iff_of_parse (parse_ops [OP_ENDIF] (by decide))] at h5
      simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
        Option.some.injEq, exists_eq_right, step_endif_iff] at h5
      obtain ⟨hn3, -, rfl⟩ := h5
      refine ⟨sel, R, rfl, by omega, by simpa [hsel] using hlen1, ?_⟩
      simp only [hsel, Bool.false_eq_true, ↓reduceIte]
      exact mkSt_congr (by omega) (by omega)
    · rw [hsel] at h2
      obtain ⟨-, hlen0, rfl⟩ := (runs_pushes_ifTrue_iff h0 (Or.inr ⟨hn1, hRlen⟩)).mp h2
      rw [runs_iff_of_parse (parse_ops [OP_ELSE] (by decide))] at h3
      simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
        Option.some.injEq, exists_eq_right, step_else_iff, Bool.not_true] at h3
      obtain ⟨hn2, hlen0', rfl⟩ := h3
      obtain ⟨-, -, rfl⟩ := (runs_pushes_ifFalse_iff h1 (Or.inr ⟨hn2, hlen0'⟩)).mp h4
      rw [runs_iff_of_parse (parse_ops [OP_ENDIF] (by decide))] at h5
      simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
        Option.some.injEq, exists_eq_right, step_endif_iff] at h5
      obtain ⟨hn3, -, rfl⟩ := h5
      refine ⟨sel, R, rfl, by omega, by simpa [hsel] using hlen0, ?_⟩
      simp only [hsel, ↓reduceIte]
      exact mkSt_congr (by omega) (by omega)
  · rintro ⟨sel, R, rfl, hn3, hlen, rfl⟩
    have hn1 : n + 1 ≤ MAX_OPS := by omega
    have hRlen : R.length ≤ MAX_STACK := by split_ifs at hlen <;> omega
    cases hsel : castToBool sel
    · simp only [hsel, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
      refine ⟨mkStIf (bs1.reverse ++ R) [true] (n + 2)
        (pc + 1 + (concatBytes (bs0.map encodePush)).size + 1 +
          (concatBytes (bs1.map encodePush)).size) pb, ?_, ?_⟩
      · rw [Runs.append_iff ((hpi.append hp0).append hpe) hp1]
        refine ⟨mkStIf R [true] (n + 2)
          (pc + 1 + (concatBytes (bs0.map encodePush)).size + 1) pb, ?_, ?_⟩
        · rw [Runs.append_iff (hpi.append hp0) hpe]
          refine ⟨mkStIf R [false] (n + 1) (pc + 1 + (concatBytes (bs0.map encodePush)).size) pb,
            ?_, ?_⟩
          · rw [Runs.append_iff hpi hp0]
            refine ⟨mkStIf R [false] (n + 1) (pc + 1) pb, ?_, ?_⟩
            · rw [runs_iff_of_parse (parse_ops [OP_IF] (by decide))]
              simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil,
                Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right, step_if_iff]
              exact ⟨sel, R, rfl, hn1, hRlen, by simp [hsel]⟩
            · exact (runs_pushes_ifFalse_iff h0 (Or.inr ⟨hn1, hRlen⟩)).mpr ⟨hn1, hRlen, rfl⟩
          · rw [runs_iff_of_parse (parse_ops [OP_ELSE] (by decide))]
            simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil,
              Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right, step_else_iff,
              Bool.not_false]
            exact ⟨by omega, hRlen, trivial⟩
        · exact (runs_pushes_ifTrue_iff h1 (Or.inr ⟨by omega, hRlen⟩)).mpr ⟨by omega, hlen, rfl⟩
      · rw [runs_iff_of_parse (parse_ops [OP_ENDIF] (by decide))]
        simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil,
          Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right, step_endif_iff]
        exact ⟨by omega, by simp; omega, mkSt_congr (by omega) (by omega)⟩
    · simp only [hsel, ↓reduceIte] at hlen ⊢
      refine ⟨mkStIf (bs0.reverse ++ R) [false] (n + 2)
        (pc + 1 + (concatBytes (bs0.map encodePush)).size + 1 +
          (concatBytes (bs1.map encodePush)).size) pb, ?_, ?_⟩
      · rw [Runs.append_iff ((hpi.append hp0).append hpe) hp1]
        refine ⟨mkStIf (bs0.reverse ++ R) [false] (n + 2)
          (pc + 1 + (concatBytes (bs0.map encodePush)).size + 1) pb, ?_, ?_⟩
        · rw [Runs.append_iff (hpi.append hp0) hpe]
          refine ⟨mkStIf (bs0.reverse ++ R) [true] (n + 1)
            (pc + 1 + (concatBytes (bs0.map encodePush)).size) pb, ?_, ?_⟩
          · rw [Runs.append_iff hpi hp0]
            refine ⟨mkStIf R [true] (n + 1) (pc + 1) pb, ?_, ?_⟩
            · rw [runs_iff_of_parse (parse_ops [OP_IF] (by decide))]
              simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil,
                Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right, step_if_iff]
              exact ⟨sel, R, rfl, hn1, hRlen, by simp [hsel]⟩
            · exact (runs_pushes_ifTrue_iff h0 (Or.inr ⟨hn1, hRlen⟩)).mpr ⟨hn1, hlen, rfl⟩
          · rw [runs_iff_of_parse (parse_ops [OP_ELSE] (by decide))]
            simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil,
              Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right, step_else_iff,
              Bool.not_true]
            exact ⟨by omega, by simp; omega, trivial⟩
        · exact (runs_pushes_ifFalse_iff h1 (Or.inr ⟨by omega, by simp; omega⟩)).mpr
            ⟨by omega, by simp; omega, rfl⟩
      · rw [runs_iff_of_parse (parse_ops [OP_ENDIF] (by decide))]
        simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil,
          Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right, step_endif_iff]
        exact ⟨by omega, by simp; omega, mkSt_congr (by omega) (by omega)⟩

/-! ### Leading owner `OP_CHECKSIGVERIFY` and trailing truthy pad + `CLEANSTACK` -/

/-- Leading owner ECDSA check `<pub> OP_CHECKSIGVERIFY` (used by `tags-80-v2`, `tags-88-v2`,
and `tags-87`). -/
def starOwnerPrefix (pub : ByteArray) : ByteArray :=
  encodePush pub ++ ByteArray.mk #[OP_CHECKSIGVERIFY]

theorem parses_starOwnerPrefix {pub : ByteArray} (hpub : pub.size ≤ MAX_PUSH) :
    Parses (starOwnerPrefix pub) :=
  (parses_push hpub).append (parses_ops [OP_CHECKSIGVERIFY] (by decide))

theorem starOwnerPrefix_size_eq (pub : ByteArray) :
    (starOwnerPrefix pub).size = (encodePush pub).size + 1 := by
  unfold starOwnerPrefix; rw [ByteArray.size_append]; rfl

theorem starOwnerPrefix_size {pub : ByteArray} (hpub : pub.size = 33) :
    (starOwnerPrefix pub).size = 35 := by
  rw [starOwnerPrefix_size_eq, encodePush_size_33 hpub]

/-- Exact characterization of leading `<pub> OP_CHECKSIGVERIFY`: pops `ownerSig` from the top
of the stack, verifies it against `pub` at `pb`, and increments `nOpCount` by 1. -/
theorem runs_starOwnerPrefix_iff {pub : ByteArray} (hpub : pub.size ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    Runs ops ver script (starOwnerPrefix pub) (mkSt S n pc pb) st' ↔
      ∃ ownerSig R, S = ownerSig :: R ∧
        checkSig ops ver (singleSigScriptCode ver script pb ownerSig) ownerSig pub = some true ∧
        n + 1 ≤ MAX_OPS ∧ R.length + 2 ≤ MAX_STACK ∧
        st' = mkSt R (n + 1) (pc + (starOwnerPrefix pub).size) pb := by
  rw [starOwnerPrefix_size_eq]
  conv_lhs => unfold starOwnerPrefix
  rw [Runs.append_iff (parses_push hpub) (parses_ops [OP_CHECKSIGVERIFY] (by decide))]
  constructor
  · rintro ⟨st1, h1, h2⟩
    rw [runs_push_iff hpub] at h1
    obtain ⟨hn, hlen1, rfl⟩ := h1
    rw [runs_iff_of_parse (parse_ops [OP_CHECKSIGVERIFY] (by decide))] at h2
    simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
      Option.some.injEq, exists_eq_right, step_checksigverify_iff] at h2
    obtain ⟨pub', ownerSig, R, hcons, hok, hn1, -, rfl⟩ := h2
    cases hcons
    exact ⟨ownerSig, R, rfl, hok, hn1, by simp at hlen1; omega,
      mkSt_congr rfl (by omega)⟩
  · rintro ⟨ownerSig, R, rfl, hok, hn1, hlen2, rfl⟩
    refine ⟨mkSt (pub :: ownerSig :: R) n (pc + (encodePush pub).size) pb,
      (runs_push_iff hpub).mpr ⟨by omega, by simp; omega, rfl⟩, ?_⟩
    rw [runs_iff_of_parse (parse_ops [OP_CHECKSIGVERIFY] (by decide))]
    simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
      Option.some.injEq, exists_eq_right, step_checksigverify_iff]
    exact ⟨pub, ownerSig, R, rfl, hok, hn1, by omega, mkSt_congr rfl (by omega)⟩

/-- Trailing truthy pad + SegWit v0 `CLEANSTACK`: running `encodePush pad` ends in a single
truthy stack element `[top]` if and only if the pre-pad stack `S` is empty, `top = pad`,
and `castToBool pad = true`. -/
theorem runs_pad_cleanstack_iff {pad : ByteArray} (hpad : pad.size ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} {top : ByteArray} :
    (Runs ops ver script (encodePush pad) (mkSt S n pc pb) st' ∧
      st'.stack = [top] ∧ castToBool top = true) ↔
      S = [] ∧ top = pad ∧ castToBool pad = true ∧ n ≤ MAX_OPS ∧
        st' = mkSt [pad] n (pc + (encodePush pad).size) pb := by
  rw [runs_push_iff hpad]
  constructor
  · rintro ⟨⟨hn, -, rfl⟩, hstk, hbool⟩
    simp only [List.cons.injEq] at hstk
    obtain ⟨rfl, rfl⟩ := hstk
    exact ⟨rfl, rfl, hbool, hn, rfl⟩
  · rintro ⟨rfl, rfl, hbool, hn, rfl⟩
    exact ⟨⟨hn, by decide, rfl⟩, rfl, hbool⟩

/-- Any multi-byte pad whose first byte is nonzero (e.g. `pad[0] = 0x01` in Rust's `pad_seed`
fallback when all bytes would otherwise encode `0` or `-0`) satisfies `castToBool pad = true`. -/
theorem castToBool_of_head_nonzero {b0 b1 : UInt8} {rest : List UInt8} (hb0 : b0 ≠ 0x00) :
    castToBool (ByteArray.mk (Array.mk (b0 :: b1 :: rest))) = true := by
  unfold castToBool castToBoolList
  simp [hb0]

/-- `castToBoolList` returns `true` whenever the byte list contains a nonzero byte strictly
before the final byte. -/
theorem castToBoolList_of_exists_prefix_nonzero :
    ∀ {xs : List UInt8} {last : UInt8},
      (∃ b ∈ xs, b ≠ 0x00) → castToBoolList (xs ++ [last]) = true
  | [], _, ⟨_, hmem, _⟩ => by simp at hmem
  | [x], last, ⟨b, hmem, hb⟩ => by
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp [castToBoolList, hb]
  | x :: y :: xs, last, ⟨b, hmem, hb⟩ => by
    simp only [List.cons_append, castToBoolList]
    by_cases hx : x ≠ 0x00
    · simp [hx]
    · simp only [bne_iff_ne, hx, ↓reduceIte]
      have hmem' : b ∈ y :: xs := by
        cases List.mem_cons.mp hmem with
        | inl hbx => exact absurd (hbx ▸ hb) hx
        | inr hrest => exact hrest
      exact castToBoolList_of_exists_prefix_nonzero (xs := y :: xs) (last := last) ⟨b, hmem', hb⟩

/-- Matches Rust's exact `is_script_false` guard in `tags_v2.rs` / `proven.rs`: any non-empty
byte array whose last byte is not `0x00`/`0x80`, OR which has a nonzero byte before its last
byte, satisfies `castToBool = true`. -/
theorem castToBool_eq_true_of_not_script_false {pad : ByteArray} (hne : 0 < pad.size)
    (hnotfalse : ¬ ((pad[pad.size - 1]'(by omega) = 0x00 ∨ pad[pad.size - 1]'(by omega) = 0x80) ∧
      ∀ i (hi : i < pad.size - 1), pad[i]'(by omega) = 0x00)) :
    castToBool pad = true := by
  have hlen : pad.data.toList.length = pad.size := byteArray_data_toList_length pad
  have hneList : pad.data.toList ≠ [] := by
    intro h0; rw [h0] at hlen; simp at hlen; omega
  have hrevne : pad.data.toList.reverse ≠ [] := by simp [hneList]
  obtain ⟨last, revInit, hrev⟩ := List.exists_cons_of_ne_nil hrevne
  set xs := revInit.reverse
  have hsplit : pad.data.toList = xs ++ [last] := by
    have := congrArg List.reverse hrev
    simpa [xs] using this
  have hxs_len : xs.length = pad.size - 1 := by
    have := congrArg List.length hsplit
    simp only [List.length_append, List.length_singleton, hlen] at this
    omega
  have hlast_eq : pad[pad.size - 1]'(by omega) = last := by
    rw [byteArray_getElem_eq_toList]
    simp [hsplit, hxs_len]
  unfold castToBool
  rw [hsplit]
  by_cases hex : ∃ b ∈ xs, b ≠ 0x00
  · exact castToBoolList_of_exists_prefix_nonzero hex
  · push Not at hex
    have hall : ∀ i (hi : i < pad.size - 1), pad[i]'(by omega) = 0x00 := by
      intro i hi
      rw [byteArray_getElem_eq_toList]
      have hi' : i < xs.length := by omega
      have hget : (xs ++ [last])[i]'(by simp; omega) = xs[i]'hi' := List.getElem_append_left hi'
      simpa [hsplit, hget] using hex (xs[i]'hi') (List.getElem_mem hi')
    have hlast_ne : ¬ (last = 0x00 ∨ last = 0x80) := by
      intro hl
      exact hnotfalse ⟨by rwa [hlast_eq], hall⟩
    push Not at hlast_ne
    clear hnotfalse hsplit hlen hneList hrevne hrev hxs_len hlast_eq hall
    revert hex
    induction xs with
    | nil => intro _; simp [castToBoolList, hlast_ne.1, hlast_ne.2]
    | cons x xs ih =>
      intro hex
      have hx0 : x = 0x00 := hex x List.mem_cons_self
      subst hx0
      cases xs with
      | nil => simp [castToBoolList, hlast_ne.1, hlast_ne.2]
      | cons y ys =>
        simp only [List.cons_append, castToBoolList, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte]
        exact ih (fun b hb => hex b (List.mem_cons_of_mem _ hb))

/-! ### Star Hub (`starHub`) and `cmsv_cleanstack_forces_m_eq_n` -/

/-- Execute `k` consecutive `OP_CHECKSIGVERIFY` opcodes, checking `k` `(pub, sig)` pairs from
the top of the stack. -/
def starChecksigBatch (k : ℕ) : ByteArray :=
  ByteArray.mk (Array.replicate k OP_CHECKSIGVERIFY)

theorem starChecksigBatch_eq (k : ℕ) :
    starChecksigBatch k = ByteArray.mk (List.replicate k OP_CHECKSIGVERIFY).toArray := by
  unfold starChecksigBatch; simp

theorem parse_starChecksigBatch (k : ℕ) :
    parseScript (starChecksigBatch k) = some ((List.replicate k OP_CHECKSIGVERIFY).map opItem) := by
  rw [starChecksigBatch_eq]
  apply parse_ops
  intro o ho
  rw [List.eq_of_mem_replicate ho]
  decide

theorem parses_starChecksigBatch (k : ℕ) : Parses (starChecksigBatch k) :=
  ⟨_, parse_starChecksigBatch k⟩

theorem starChecksigBatch_size (k : ℕ) : (starChecksigBatch k).size = k := by
  unfold starChecksigBatch; simp [ByteArray.size]

/-- Exact characterization of `k` consecutive `OP_CHECKSIGVERIFY` opcodes on `mkSt S n pc pb`. -/
theorem runs_starChecksigBatch_iff {k : ℕ} {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    Runs ops ver script (starChecksigBatch k) (mkSt S n pc pb) st' ↔
      ∃ pairs rest,
        pairs.length = 2 * k ∧
        S = pairs ++ rest ∧
        (∀ j : Fin k,
          checkSig ops ver
            (singleSigScriptCode ver script pb (pairs.getD (2 * j.val + 1) ByteArray.empty))
            (pairs.getD (2 * j.val + 1) ByteArray.empty)
            (pairs.getD (2 * j.val) ByteArray.empty) = some true) ∧
        (k = 0 ∨ (n + k ≤ MAX_OPS ∧ rest.length + 2 * (k - 1) ≤ MAX_STACK)) ∧
        st' = mkSt rest (n + k) (pc + k) pb := by
  rw [runs_iff_of_parse (parse_starChecksigBatch k)]
  induction k generalizing S n pc with
  | zero =>
    simp only [List.replicate_zero, List.map_nil, evalOps_nil, Option.some.injEq, Nat.mul_zero,
      Nat.add_zero, IsEmpty.forall_iff, true_and, true_or]
    constructor
    · intro h; exact ⟨[], S, rfl, rfl, h.symm⟩
    · rintro ⟨pairs, rest, hlen, rfl, rfl⟩
      have hnil : pairs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil; rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.map_cons, evalOps_cons, Option.bind_eq_some_iff,
      step_checksigverify_iff, Nat.succ_ne_zero, false_or, Nat.add_sub_cancel]
    constructor
    · rintro ⟨st1, ⟨pub, sig, R, rfl, hok, hn1, hRlen, rfl⟩, hrest⟩
      obtain ⟨pairs, rest, hplen, rfl, hpairs, hkcond, rfl⟩ := ih.mp hrest
      refine ⟨pub :: sig :: pairs, rest, by simp [hplen]; omega, rfl, ?_, ?_,
        mkSt_congr (by omega) (by omega)⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa [List.getD] using hok
        | succ j' =>
          have h1 : (pub :: sig :: pairs).getD (2 * (j'.val + 1) + 1) ByteArray.empty =
              pairs.getD (2 * j'.val + 1) ByteArray.empty := by
            rw [show 2 * (j'.val + 1) + 1 = (2 * j'.val + 1) + 2 by omega]; rfl
          have h0 : (pub :: sig :: pairs).getD (2 * (j'.val + 1)) ByteArray.empty =
              pairs.getD (2 * j'.val) ByteArray.empty := by
            rw [show 2 * (j'.val + 1) = (2 * j'.val) + 2 by omega]; rfl
          rw [Fin.val_succ, h1, h0]
          exact hpairs j'
      · cases k with
        | zero =>
          have hnil : pairs = [] := List.eq_nil_of_length_eq_zero hplen
          subst hnil
          exact ⟨by omega, by simpa using hRlen⟩
        | succ k' =>
          simp only [Nat.succ_ne_zero, false_or] at hkcond
          exact ⟨by omega, by simp [hplen] at hRlen; omega⟩
    · rintro ⟨pairs, rest, hplen, rfl, hpairs, ⟨hnk, hstk⟩, rfl⟩
      rcases pairs with _ | ⟨pub, _ | ⟨sig, pairs'⟩⟩
      · simp at hplen
      · simp at hplen; omega
      have hplen' : pairs'.length = 2 * k := by simp at hplen; omega
      have hok0 : checkSig ops ver (singleSigScriptCode ver script pb sig) sig pub = some true := by
        simpa [List.getD] using hpairs 0
      refine ⟨mkSt (pairs' ++ rest) (n + 1) (pc + 1) pb,
        ⟨pub, sig, pairs' ++ rest, rfl, hok0, by omega, by simp [hplen']; omega, rfl⟩, ?_⟩
      apply ih.mpr
      refine ⟨pairs', rest, hplen', rfl, ?_, ?_, mkSt_congr (by omega) (by omega)⟩
      · intro j
        have h1 : (pub :: sig :: pairs').getD (2 * (j.val + 1) + 1) ByteArray.empty =
            pairs'.getD (2 * j.val + 1) ByteArray.empty := by
          rw [show 2 * (j.val + 1) + 1 = (2 * j.val + 1) + 2 by omega]; rfl
        have h0 : (pub :: sig :: pairs').getD (2 * (j.val + 1)) ByteArray.empty =
            pairs'.getD (2 * j.val) ByteArray.empty := by
          rw [show 2 * (j.val + 1) = (2 * j.val) + 2 by omega]; rfl
        have hpj := hpairs j.succ
        rw [Fin.val_succ, h1, h0] at hpj
        exact hpj
      · cases k with
        | zero => left; rfl
        | succ k' => right; exact ⟨by omega, by omega⟩

/-- `<nk> OP_CHECKMULTISIGVERIFY` bytecode segment (for `nk ≤ MAX_MULTISIG_KEYS`). -/
def starNumCmsv (nk : ℕ) : ByteArray :=
  encodeSmallInt nk ++ ByteArray.mk #[OP_CHECKMULTISIGVERIFY]

theorem parses_starNumCmsv {nk : ℕ} (hnk : nk ≤ MAX_MULTISIG_KEYS) :
    Parses (starNumCmsv nk) :=
  (parses_num (lt_of_le_of_lt hnk (by decide))).append
    (parses_ops [OP_CHECKMULTISIGVERIFY] (by decide))

theorem starNumCmsv_size {nk : ℕ} :
    (starNumCmsv nk).size = (encodeSmallInt nk).size + 1 := by
  unfold starNumCmsv; rw [ByteArray.size_append]; rfl

/-- Exact characterization of `<nk> OP_CHECKMULTISIGVERIFY` on `mkSt S n pc pb`. -/
theorem runs_starNumCmsv_iff {nk : ℕ} (hnk : nk ≤ MAX_MULTISIG_KEYS)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    Runs ops ver script (starNumCmsv nk) (mkSt S n pc pb) st' ↔
      ∃ keys nsBytes, ∃ ns : ℕ, ∃ sigs dummy rest,
        keys.length = nk ∧
        decodeNum nsBytes = some (ns : ℤ) ∧
        ns ≤ nk ∧
        sigs.length = ns ∧
        dummy.size = 0 ∧
        S = keys ++ (nsBytes :: (sigs ++ (dummy :: rest))) ∧
        checkMultisigLoop ops ver (multisigScriptCode ver script pb sigs) sigs keys = some true ∧
        n + 1 + nk ≤ MAX_OPS ∧
        S.length + 1 ≤ MAX_STACK ∧
        st' = mkSt rest (n + 1 + nk) (pc + (starNumCmsv nk).size) pb := by
  have hlt31 : nk < 2 ^ 31 := lt_of_le_of_lt hnk (by decide)
  have hdec := decodeNum_encodeNum_nat hlt31
  rw [starNumCmsv_size]
  conv_lhs => unfold starNumCmsv
  rw [Runs.append_iff (parses_num hlt31) (parses_ops [OP_CHECKMULTISIGVERIFY] (by decide))]
  constructor
  · rintro ⟨st1, h1, h2⟩
    rw [runs_iff_of_parse (parse_num hlt31)] at h1
    simp only [evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
      exists_eq_right, step_num_iff hlt31] at h1
    obtain ⟨hn0, hSlen, rfl⟩ := h1
    rw [runs_iff_of_parse (parse_ops [OP_CHECKMULTISIGVERIFY] (by decide))] at h2
    simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
      Option.some.injEq, exists_eq_right, step_checkmultisigverify_iff] at h2
    obtain ⟨nkBytes, s1, nk', keys, nsBytes, s3, ns, sigs, dummy, rest,
      hcons, hnk', -, hops, hkeys_len, hs1, hns, hns_le, hsigs_len, hs3, hdummy, hloop, -, rfl⟩ := h2
    cases hcons
    rw [hdec] at hnk'
    have hnk_eq : nk' = nk := by
      have := Option.some.inj hnk'
      omega
    subst hnk_eq
    subst hs3
    exact ⟨keys, nsBytes, ns, sigs, dummy, rest, hkeys_len, hns, hns_le, hsigs_len, hdummy,
      hs1, hloop, hops, hSlen, mkSt_congr rfl (by omega)⟩
  · rintro ⟨keys, nsBytes, ns, sigs, dummy, rest,
      hkeys_len, hns, hns_le, hsigs_len, hdummy, hSeq, hloop, hops, hSlen, rfl⟩
    refine ⟨mkSt (encodeNum (nk : ℤ) :: S) n (pc + (encodeSmallInt nk).size) pb, ?_, ?_⟩
    · rw [runs_iff_of_parse (parse_num hlt31)]
      simp only [evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
        exists_eq_right, step_num_iff hlt31]
      exact ⟨by omega, hSlen, trivial⟩
    · rw [runs_iff_of_parse (parse_ops [OP_CHECKMULTISIGVERIFY] (by decide))]
      simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
        Option.some.injEq, exists_eq_right, step_checkmultisigverify_iff]
      have hrest_len : rest.length ≤ MAX_STACK := by
        rw [hSeq] at hSlen
        simp only [List.length_append, List.length_cons] at hSlen
        omega
      exact ⟨encodeNum (nk : ℤ), S, nk, keys, nsBytes, sigs ++ (dummy :: rest), ns, sigs, dummy,
        rest, rfl, hdec, hnk, hops, hkeys_len, hSeq, hns, hns_le, hsigs_len, rfl, hdummy, hloop,
        hrest_len, mkSt_congr rfl (by omega)⟩

/-- General Star Hub + trailing truthy pad segment:
`kPre × OP_CHECKSIGVERIFY ++ <nk> OP_CHECKMULTISIGVERIFY ++ kPost × OP_CHECKSIGVERIFY ++ <pad>`.
* `tags-80-v2` / `tags-88-v2`: `kPre = 1, nk = 12, kPost = 3`, `pad.size = 16`.
* `tags-87`: `kPre = 0, nk = 15, kPost = 3`, `pad.size = 17`. -/
def starHub (kPre nk kPost : ℕ) (pad : ByteArray) : ByteArray :=
  starChecksigBatch kPre ++ starNumCmsv nk ++ starChecksigBatch kPost ++ encodePush pad

theorem starHub_size (kPre nk kPost : ℕ) (pad : ByteArray) :
    (starHub kPre nk kPost pad).size =
      kPre + (starNumCmsv nk).size + kPost + (encodePush pad).size := by
  unfold starHub
  simp only [ByteArray.size_append, starChecksigBatch_size]

theorem parses_starHub {kPre nk kPost : ℕ} {pad : ByteArray}
    (hnk : nk ≤ MAX_MULTISIG_KEYS) (hpad : pad.size ≤ MAX_PUSH) :
    Parses (starHub kPre nk kPost pad) :=
  (((parses_starChecksigBatch kPre).append (parses_starNumCmsv hnk)).append
    (parses_starChecksigBatch kPost)).append (parses_push hpad)

/-- **`cmsv_cleanstack_forces_m_eq_n`**: in a Star Hub (`kPre` leading `OP_CHECKSIGVERIFY`,
`<nk> OP_CHECKMULTISIGVERIFY`, `kPost` trailing `OP_CHECKSIGVERIFY`, and trailing `<pad>`)
executing on a stack `S` of exact length `2 * kPre + 2 * nk + 2 + 2 * kPost`, SegWit v0
`CLEANSTACK` (`st.stack = [top]`) forces:
1. the witness-supplied multisig signature count `ns` to equal `nk` (`m = n`),
2. BIP-147 `NULLDUMMY` (`dummy.size = 0`),
3. `top = pad` with `castToBool pad = true` (when accepting),
4. every `pre`, every 1-to-1 lockstep multisig, and every `post` `(sig, pub)` pair to pass
   `checkSig` at `pb`, and
5. exact op-count increment `kPre + 1 + nk + kPost`. -/
theorem cmsv_cleanstack_forces_m_eq_n {kPre nk kPost : ℕ} {pad : ByteArray}
    (hnk : nk ≤ MAX_MULTISIG_KEYS) (hpad : pad.size ≤ MAX_PUSH)
    {S : Stack} (hSlen : S.length = 2 * kPre + 2 * nk + 2 + 2 * kPost)
    {n pc pb : ℕ} {st : ExecState} {top : ByteArray}
    (hrun : Runs ops ver script (starHub kPre nk kPost pad) (mkSt S n pc pb) st)
    (hclean : st.stack = [top]) (htrue : castToBool top = true) :
    ∃ prePairs keys nsBytes, ∃ ns : ℕ, ∃ sigs dummy postPairs,
      ns = nk ∧
      prePairs.length = 2 * kPre ∧
      keys.length = nk ∧
      decodeNum nsBytes = some (ns : ℤ) ∧
      sigs.length = nk ∧
      dummy.size = 0 ∧
      postPairs.length = 2 * kPost ∧
      S = prePairs ++ (keys ++ (nsBytes :: (sigs ++ (dummy :: postPairs)))) ∧
      (∀ j : Fin kPre,
        checkSig ops ver
          (singleSigScriptCode ver script pb (prePairs.getD (2 * j.val + 1) ByteArray.empty))
          (prePairs.getD (2 * j.val + 1) ByteArray.empty)
          (prePairs.getD (2 * j.val) ByteArray.empty) = some true) ∧
      (∀ i : Fin nk,
        checkSig ops ver
          (multisigScriptCode ver script pb sigs)
          (sigs.getD i.val ByteArray.empty)
          (keys.getD i.val ByteArray.empty) = some true) ∧
      (∀ j : Fin kPost,
        checkSig ops ver
          (singleSigScriptCode ver script pb (postPairs.getD (2 * j.val + 1) ByteArray.empty))
          (postPairs.getD (2 * j.val + 1) ByteArray.empty)
          (postPairs.getD (2 * j.val) ByteArray.empty) = some true) ∧
      top = pad ∧
      castToBool pad = true ∧
      n + kPre + 1 + nk + kPost ≤ MAX_OPS ∧
      st = mkSt [pad] (n + kPre + 1 + nk + kPost)
        (pc + (starHub kPre nk kPost pad).size) pb := by
  have hpc := hrun.pc
  have hp1 := parses_starChecksigBatch kPre
  have hp2 := parses_starNumCmsv hnk
  have hp3 := parses_starChecksigBatch kPost
  have hp4 := parses_push hpad
  unfold starHub at hrun
  rw [Runs.append_iff ((hp1.append hp2).append hp3) hp4] at hrun
  obtain ⟨st3, h13, h4⟩ := hrun
  rw [Runs.append_iff (hp1.append hp2) hp3] at h13
  obtain ⟨st2, h12, h3⟩ := h13
  rw [Runs.append_iff hp1 hp2] at h12
  obtain ⟨st1, h1, h2⟩ := h12
  obtain ⟨prePairs, S1, hpreLen, hSeq, hpreOk, -, rfl⟩ := runs_starChecksigBatch_iff.mp h1
  obtain ⟨keys, nsBytes, ns, sigs, dummy, S2, hkeysLen, hns, hnsLe, hsigsLen, hdummy,
    hS1eq, hloop, hops2, -, rfl⟩ := (runs_starNumCmsv_iff hnk).mp h2
  obtain ⟨postPairs, S3, hpostLen, hS2eq, hpostOk, hkpostCond, rfl⟩ :=
    runs_starChecksigBatch_iff.mp h3
  obtain ⟨hS3nil, rfl, hpadTrue, hops4, rfl⟩ :=
    (runs_pad_cleanstack_iff hpad).mp ⟨h4, hclean, htrue⟩
  subst hS3nil
  simp only [List.append_nil] at hS2eq
  rw [hS2eq] at hS1eq
  rw [hS1eq] at hSeq
  have hS_calc : S.length = 2 * kPre + nk + 1 + ns + 1 + 2 * kPost := by
    rw [hSeq]
    simp only [List.length_append, List.length_cons, hpreLen, hkeysLen, hsigsLen, hpostLen]
    omega
  have hns_eq : ns = nk := by omega
  have hms_ok : ∀ i : Fin nk,
      checkSig ops ver (multisigScriptCode ver script pb sigs)
        (sigs.getD i.val ByteArray.empty) (keys.getD i.val ByteArray.empty) = some true := by
    have hlock := (checkMultisigLoop_eq_len_iff (by omega : sigs.length = keys.length)).mp hloop
    intro i
    have hiS : i.val < sigs.length := by omega
    have hiK : i.val < keys.length := by omega
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiS,
      List.getElem?_eq_getElem hiK] using hlock i.val hiS
  have hops_tot : n + kPre + 1 + nk + kPost ≤ MAX_OPS := by
    cases kPost with
    | zero => omega
    | succ k' =>
      simp only [Nat.succ_ne_zero, false_or] at hkpostCond
      omega
  refine ⟨prePairs, keys, nsBytes, ns, sigs, dummy, postPairs, hns_eq, hpreLen, hkeysLen, hns,
    by omega, hdummy, hpostLen, hSeq, hpreOk, hms_ok, hpostOk, rfl, hpadTrue, hops_tot, ?_⟩
  exact mkSt_congr (by omega) hpc

/-- Forward (completeness) direction of `starHub` when `ns = nk` and `castToBool pad = true`. -/
theorem runs_starHub_complete {kPre nk kPost : ℕ} {pad : ByteArray}
    (hnk : nk ≤ MAX_MULTISIG_KEYS) (hpad : pad.size ≤ MAX_PUSH)
    {prePairs keys sigs postPairs : List ByteArray} {nsBytes dummy : ByteArray}
    (hpreLen : prePairs.length = 2 * kPre)
    (hkeysLen : keys.length = nk)
    (hns : decodeNum nsBytes = some (nk : ℤ))
    (hsigsLen : sigs.length = nk)
    (hdummy : dummy.size = 0)
    (hpostLen : postPairs.length = 2 * kPost)
    {n pc pb : ℕ}
    (hpreOk : ∀ j : Fin kPre,
      checkSig ops ver
        (singleSigScriptCode ver script pb (prePairs.getD (2 * j.val + 1) ByteArray.empty))
        (prePairs.getD (2 * j.val + 1) ByteArray.empty)
        (prePairs.getD (2 * j.val) ByteArray.empty) = some true)
    (hmsOk : ∀ i : Fin nk,
      checkSig ops ver
        (multisigScriptCode ver script pb sigs)
        (sigs.getD i.val ByteArray.empty)
        (keys.getD i.val ByteArray.empty) = some true)
    (hpostOk : ∀ j : Fin kPost,
      checkSig ops ver
        (singleSigScriptCode ver script pb (postPairs.getD (2 * j.val + 1) ByteArray.empty))
        (postPairs.getD (2 * j.val + 1) ByteArray.empty)
        (postPairs.getD (2 * j.val) ByteArray.empty) = some true)
    (hops : n + kPre + 1 + nk + kPost ≤ MAX_OPS)
    (hstk : 2 * kPre + 2 * nk + 2 + 2 * kPost + 1 ≤ MAX_STACK) :
    Runs ops ver script (starHub kPre nk kPost pad)
      (mkSt (prePairs ++ (keys ++ (nsBytes :: (sigs ++ (dummy :: postPairs))))) n pc pb)
      (mkSt [pad] (n + kPre + 1 + nk + kPost) (pc + (starHub kPre nk kPost pad).size) pb) := by
  have hp1 := parses_starChecksigBatch kPre
  have hp2 := parses_starNumCmsv hnk
  have hp3 := parses_starChecksigBatch kPost
  have hp4 := parses_push hpad
  rw [starHub_size]
  unfold starHub
  rw [Runs.append_iff ((hp1.append hp2).append hp3) hp4]
  refine ⟨mkSt [] (n + kPre + 1 + nk + kPost) (pc + kPre + (starNumCmsv nk).size + kPost) pb, ?_, ?_⟩
  · rw [Runs.append_iff (hp1.append hp2) hp3]
    refine ⟨mkSt postPairs (n + kPre + 1 + nk) (pc + kPre + (starNumCmsv nk).size) pb, ?_, ?_⟩
    · rw [Runs.append_iff hp1 hp2]
      refine ⟨mkSt (keys ++ (nsBytes :: (sigs ++ (dummy :: postPairs)))) (n + kPre) (pc + kPre) pb,
        ?_, ?_⟩
      · apply runs_starChecksigBatch_iff.mpr
        refine ⟨prePairs, keys ++ (nsBytes :: (sigs ++ (dummy :: postPairs))), hpreLen, rfl, hpreOk,
          ?_, rfl⟩
        cases kPre with
        | zero => left; rfl
        | succ k' =>
          right
          refine ⟨by omega, ?_⟩
          simp only [List.length_append, List.length_cons, hkeysLen, hsigsLen, hpostLen]
          omega
      · apply (runs_starNumCmsv_iff hnk).mpr
        have hloop : checkMultisigLoop ops ver (multisigScriptCode ver script pb sigs) sigs keys
            = some true := by
          apply (checkMultisigLoop_eq_len_iff (by omega)).mpr
          intro i hi
          have hiK : i < keys.length := by omega
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem hiK] using hmsOk ⟨i, by omega⟩
        refine ⟨keys, nsBytes, nk, sigs, dummy, postPairs, hkeysLen, hns, le_refl nk, hsigsLen,
          hdummy, rfl, hloop, by omega, ?_, rfl⟩
        simp only [List.length_append, List.length_cons, hkeysLen, hsigsLen, hpostLen]
        omega
    · apply runs_starChecksigBatch_iff.mpr
      refine ⟨postPairs, [], hpostLen, by simp, hpostOk, ?_, mkSt_congr (by omega) (by omega)⟩
      cases kPost with
      | zero => left; rfl
      | succ k' => right; exact ⟨by omega, by simp; omega⟩
  · apply (runs_push_iff hpad).mpr
    exact ⟨hops, by decide, mkSt_congr rfl (by omega)⟩

/-! ### `OP_SIZE OP_PICK` star-gate extraction and DER dead-zone `[64..=73]` exclusion -/

theorem parseStrictDER_size_ge {sig : ByteArray} {x : ℕ × ℕ × Fin 256}
    (h : parseStrictDER sig = some x) : 9 ≤ sig.size := by
  unfold parseStrictDER at h
  dsimp only at h
  by_cases h1 : sig.size < 9 ∨ sig.size > 73
  · rw [ite_eq_left h1] at h; cases h
  · omega

theorem parseStrictDER_first_byte {sig : ByteArray} {x : ℕ × ℕ × Fin 256}
    (h : parseStrictDER sig = some x) : byteAt sig 0 = 0x30 := by
  unfold parseStrictDER at h
  dsimp only at h
  by_cases h1 : sig.size < 9 ∨ sig.size > 73
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h0 : (byteAt sig 0 != 0x30) = true
  · rw [ite_eq_left h0] at h; cases h
  simpa using h0

/-- A strict-DER signature (which always starts with `0x30`) can never pass `isValidPubkey`
(whose first byte must be `0x02`/`0x03`/`0x04`/`0x06`/`0x07`). -/
theorem isValidPubkey_eq_false_of_parseStrictDER {sig : ByteArray} {x : ℕ × ℕ × Fin 256}
    (h : parseStrictDER sig = some x) : isValidPubkey sig = false := by
  have hge := parseStrictDER_size_ge h
  have hb0 := parseStrictDER_first_byte h
  have h0 : sig[0]'(by omega) = 0x30 := by
    rw [← byteAt_eq (by omega)]; exact hb0
  unfold isValidPubkey
  by_cases h33 : sig.size = 33
  · simp [h33, h0]
  · by_cases h65 : sig.size = 65
    · simp [h65, h0]
    · simp [h33, h65]

theorem isValidPubkey_eq_false_of_size_ne {b : ByteArray} (h33 : b.size ≠ 33) (h65 : b.size ≠ 65) :
    isValidPubkey b = false := by
  unfold isValidPubkey
  simp [h33, h65]

theorem isValidPubkey_eq_false_of_size_20 {b : ByteArray} (h20 : b.size = 20) :
    isValidPubkey b = false :=
  isValidPubkey_eq_false_of_size_ne (by omega) (by omega)

/-- The `OP_SIZE OP_PICK` star-gate check: `<d_t> OP_PICK OP_SIZE OP_PICK OP_CHECKSIGVERIFY`. -/
def starSizePickCheck (d_t : ℕ) : ByteArray :=
  encodeSmallInt d_t ++ ByteArray.mk #[OP_PICK, OP_SIZE, OP_PICK, OP_CHECKSIGVERIFY]

theorem starSizePickCheck_size (d_t : ℕ) :
    (starSizePickCheck d_t).size = (encodeSmallInt d_t).size + 4 := by
  unfold starSizePickCheck; rw [ByteArray.size_append]; rfl

theorem parse_starSizePickCheck {d_t : ℕ} (hd : d_t < 2 ^ 31) :
    parseScript (starSizePickCheck d_t) = some
      [numItem d_t, opItem OP_PICK, opItem OP_SIZE, opItem OP_PICK, opItem OP_CHECKSIGVERIFY] := by
  unfold starSizePickCheck
  exact parse_append' (parse_num hd)
    (parse_ops [OP_PICK, OP_SIZE, OP_PICK, OP_CHECKSIGVERIFY] (by decide)) rfl

theorem parses_starSizePickCheck {d_t : ℕ} (hd : d_t < 2 ^ 31) :
    Parses (starSizePickCheck d_t) :=
  ⟨_, parse_starSizePickCheck hd⟩

/-- Exact characterization of `<d_t> OP_PICK OP_SIZE OP_PICK OP_CHECKSIGVERIFY`: preserves `S`,
adds 4 ops, and forces `T = S[d_t]` to pass `checkSig` against `pk = (T :: S)[T.size]` (so
`9 ≤ T.size ≤ 73` and `isValidPubkey pk = true`). -/
theorem runs_starSizePickCheck_iff {d_t : ℕ} (hd : d_t < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    Runs ops ver script (starSizePickCheck d_t) (mkSt S n pc pb) st' ↔
      ∃ T pk,
        S[d_t]? = some T ∧
        (T :: S)[T.size]? = some pk ∧
        T.size < 2 ^ 31 ∧
        checkSig ops ver (singleSigScriptCode ver script pb T) T pk = some true ∧
        n + 4 ≤ MAX_OPS ∧
        S.length + 2 ≤ MAX_STACK ∧
        st' = mkSt S (n + 4) (pc + (starSizePickCheck d_t).size) pb := by
  have hdec := decodeNum_encodeNum_nat hd
  rw [starSizePickCheck_size, runs_iff_of_parse (parse_starSizePickCheck hd)]
  simp only [evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    exists_eq_right]
  constructor
  · rintro ⟨st1, h1, st2, h2, st3, h3, st4, h4, h5⟩
    obtain ⟨hn0, hlen0, rfl⟩ := (step_num_iff hd).mp h1
    obtain ⟨y1, R1, d1, T, hcons1, hdec1, hT, hn1, hlen1, rfl⟩ := step_pick_iff.mp h2
    cases hcons1
    rw [hdec] at hdec1
    have hd1 : d1 = d_t := by have := Option.some.inj hdec1; omega
    subst hd1
    obtain ⟨T', R2, hcons2, hn2, hlen2, rfl⟩ := step_size_iff.mp h3
    cases hcons2
    obtain ⟨y3, R3, d3, pk, hcons3, hdec3, hpk, hn3, hlen3, rfl⟩ := step_pick_iff.mp h4
    cases hcons3
    obtain ⟨pk', T'', R4, hcons4, hok, hn4, hlen4, rfl⟩ := step_checksigverify_iff.mp h5
    cases hcons4
    have hTder := (checkSig_true_parse hok).1
    have hTle73 : T.size ≤ 73 := parseStrictDER_size_le hTder.choose_spec
    have hTlt : T.size < 2 ^ 31 := by omega
    rw [decodeNum_encodeNum_nat hTlt] at hdec3
    have hd3 : d3 = T.size := by have := Option.some.inj hdec3; omega
    subst hd3
    exact ⟨T, pk, hT, hpk, hTlt, hok, by omega, hlen2, mkSt_congr (by omega) (by omega)⟩
  · rintro ⟨T, pk, hT, hpk, hTlt, hok, hn4, hlen2, rfl⟩
    refine ⟨mkSt (encodeNum (d_t : ℤ) :: S) n (pc + (encodeSmallInt d_t).size) pb,
      (step_num_iff hd).mpr ⟨by omega, by omega, rfl⟩,
      mkSt (T :: S) (n + 1) (pc + (encodeSmallInt d_t).size + 1) pb,
      step_pick_iff.mpr ⟨encodeNum (d_t : ℤ), S, d_t, T, rfl, hdec, hT, by omega, by omega, rfl⟩,
      mkSt (encodeNum (T.size : ℤ) :: T :: S) (n + 2) (pc + (encodeSmallInt d_t).size + 2) pb,
      step_size_iff.mpr ⟨T, S, rfl, by omega, hlen2, rfl⟩,
      mkSt (pk :: T :: S) (n + 3) (pc + (encodeSmallInt d_t).size + 3) pb,
      step_pick_iff.mpr ⟨encodeNum (T.size : ℤ), T :: S, T.size, pk, rfl,
        decodeNum_encodeNum_nat hTlt, hpk, by omega, by simp; omega, rfl⟩,
      step_checksigverify_iff.mpr ⟨pk, T, S, rfl, hok, by omega, by omega,
        mkSt_congr (by omega) (by omega)⟩⟩

/-- **DER dead-zone `[64..=73]` exclusion lemma**: if `<d_t> OP_PICK OP_SIZE OP_PICK
OP_CHECKSIGVERIFY` accepts on stack `S` with `S[d_t]? = some T`, and every item at depth
`64 ≤ d ≤ 73` in `T :: S` fails `isValidPubkey`, then **`9 ≤ T.size ≤ 63`** (zero dead-zone
hits in `[64..=73]`). -/
theorem starSizePick_dead_zone_excluded {d_t : ℕ} (hd : d_t < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (starSizePickCheck d_t) (mkSt S n pc pb) st')
    (hdz : ∀ (T : ByteArray), S[d_t]? = some T →
      ∀ (d : ℕ), 64 ≤ d → d ≤ 73 → ∀ x, (T :: S)[d]? = some x → isValidPubkey x = false) :
    ∃ T pk,
      S[d_t]? = some T ∧
      (T :: S)[T.size]? = some pk ∧
      9 ≤ T.size ∧ T.size ≤ 63 ∧
      isValidPubkey pk = true ∧
      checkSig ops ver (singleSigScriptCode ver script pb T) T pk = some true ∧
      st' = mkSt S (n + 4) (pc + (starSizePickCheck d_t).size) pb := by
  obtain ⟨T, pk, hT, hpk, -, hok, -, -, rfl⟩ := (runs_starSizePickCheck_iff hd).mp hrun
  obtain ⟨⟨rsv, hder⟩, hvalid⟩ := checkSig_true_parse hok
  have hge9 : 9 ≤ T.size := parseStrictDER_size_ge hder
  have hle73 : T.size ≤ 73 := parseStrictDER_size_le hder
  have hle63 : T.size ≤ 63 := by
    by_contra hgt
    have hfalse := hdz T hT T.size (by omega) hle73 pk hpk
    rw [hfalse] at hvalid
    cases hvalid
  exact ⟨T, pk, hT, hpk, hge9, hle63, hvalid, hok, rfl⟩

/-- Dead-zone exclusion specialized to a decidable pubkey-depth table `isPkDepth : ℕ → Bool`:
when all non-pubkey depths in `[9..=73]` fail `isValidPubkey` and `isPkDepth` is `false` on
`[64..=73]`, `T.size` is forced into `[9..=63]` AND must hit a pubkey depth (`isPkDepth T.size = true`). -/
theorem starSizePick_dead_zone_excluded_of_pkSet {d_t : ℕ} (hd : d_t < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (isPkDepth : ℕ → Bool)
    (hnonpk : ∀ (T : ByteArray), S[d_t]? = some T →
      ∀ (d : ℕ), 9 ≤ d → d ≤ 73 → isPkDepth d = false →
        ∀ x, (T :: S)[d]? = some x → isValidPubkey x = false)
    (hdz : ∀ d : ℕ, 64 ≤ d → d ≤ 73 → isPkDepth d = false)
    (hrun : Runs ops ver script (starSizePickCheck d_t) (mkSt S n pc pb) st') :
    ∃ T pk,
      S[d_t]? = some T ∧
      (T :: S)[T.size]? = some pk ∧
      9 ≤ T.size ∧ T.size ≤ 63 ∧
      isPkDepth T.size = true ∧
      isValidPubkey pk = true ∧
      checkSig ops ver (singleSigScriptCode ver script pb T) T pk = some true ∧
      st' = mkSt S (n + 4) (pc + (starSizePickCheck d_t).size) pb := by
  obtain ⟨T, pk, hT, hpk, hge9, hle63, hvalid, hok, rfl⟩ :=
    starSizePick_dead_zone_excluded hd hrun
      (fun T hT d hlo hhi x hx => hnonpk T hT d (by omega) hhi (hdz d hlo hhi) x hx)
  have hispk : isPkDepth T.size = true := by
    cases h : isPkDepth T.size with
    | true => rfl
    | false =>
      have hfalse := hnonpk T hT T.size hge9 (by omega) h pk hpk
      rw [hfalse] at hvalid
      cases hvalid
  exact ⟨T, pk, hT, hpk, hge9, hle63, hispk, hvalid, hok, rfl⟩

/-- Complete star-topology gate check (shared by `tags-80-v2`, `tags-88-v2`, and `tags-87`):
* `sigmaFirst = true`: `<d_s> OP_PICK <d_t> OP_PICK OP_SIZE OP_PICK OP_CHECKSIGVERIFY <d_a> OP_PICK OP_CHECKSIGVERIFY`
* `sigmaFirst = false`: `<d_t> OP_PICK OP_SIZE OP_PICK OP_CHECKSIGVERIFY <d_s> OP_PICK <d_a> OP_PICK OP_CHECKSIGVERIFY` -/
def starGate (sigmaFirst : Bool) (d_s d_t d_a : ℕ) : ByteArray :=
  if sigmaFirst then
    encodeSmallInt d_s ++ ByteArray.mk #[OP_PICK] ++
    starSizePickCheck d_t ++
    encodeSmallInt d_a ++ ByteArray.mk #[OP_PICK, OP_CHECKSIGVERIFY]
  else
    starSizePickCheck d_t ++
    encodeSmallInt d_s ++ ByteArray.mk #[OP_PICK] ++
    encodeSmallInt d_a ++ ByteArray.mk #[OP_PICK, OP_CHECKSIGVERIFY]

theorem parses_starGate {sigmaFirst : Bool} {d_s d_t d_a : ℕ}
    (hs : d_s < 2 ^ 31) (ht : d_t < 2 ^ 31) (ha : d_a < 2 ^ 31) :
    Parses (starGate sigmaFirst d_s d_t d_a) := by
  unfold starGate
  cases sigmaFirst
  · exact ((((parses_starSizePickCheck ht).append (parses_num hs)).append
      (parses_ops [OP_PICK] (by decide))).append (parses_num ha)).append
      (parses_ops [OP_PICK, OP_CHECKSIGVERIFY] (by decide))
  · exact ((((parses_num hs).append (parses_ops [OP_PICK] (by decide))).append
      (parses_starSizePickCheck ht)).append (parses_num ha)).append
      (parses_ops [OP_PICK, OP_CHECKSIGVERIFY] (by decide))

/-- Exact characterization of a star-topology gate (`starGate sigmaFirst d_s d_t d_a`):
preserves the stack `S`, consumes 7 ops, and verifies BOTH:
1. `(T, pk)` where `pk` sits at depth `T.size` in `T :: (if sigmaFirst then Sigma :: S else S)`,
2. `(Sigma, A)` at the same scriptCode `pb`. -/
theorem runs_starGate_iff {sigmaFirst : Bool} {d_s d_t d_a : ℕ}
    (hs : d_s < 2 ^ 31) (ht : d_t < 2 ^ 31) (ha : d_a < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    Runs ops ver script (starGate sigmaFirst d_s d_t d_a) (mkSt S n pc pb) st' ↔
      ∃ Sigma T A pk,
        S[d_s]? = some Sigma ∧
        (if sigmaFirst then (Sigma :: S)[d_t]? else S[d_t]?) = some T ∧
        (Sigma :: S)[d_a]? = some A ∧
        (T :: (if sigmaFirst then Sigma :: S else S))[T.size]? = some pk ∧
        T.size < 2 ^ 31 ∧
        checkSig ops ver (singleSigScriptCode ver script pb T) T pk = some true ∧
        checkSig ops ver (singleSigScriptCode ver script pb Sigma) Sigma A = some true ∧
        n + 7 ≤ MAX_OPS ∧
        S.length + (if sigmaFirst then 3 else 2) ≤ MAX_STACK ∧
        st' = mkSt S (n + 7) (pc + (starGate sigmaFirst d_s d_t d_a).size) pb := by
  have hdecs := decodeNum_encodeNum_nat hs
  have hdeca := decodeNum_encodeNum_nat ha
  have hp_pick_s : Parses (encodeSmallInt d_s ++ ByteArray.mk #[OP_PICK]) :=
    (parses_num hs).append (parses_ops [OP_PICK] (by decide))
  have hp_sp : Parses (starSizePickCheck d_t) := parses_starSizePickCheck ht
  have hp_tail : Parses (encodeSmallInt d_a ++ ByteArray.mk #[OP_PICK, OP_CHECKSIGVERIFY]) :=
    (parses_num ha).append (parses_ops [OP_PICK, OP_CHECKSIGVERIFY] (by decide))
  have hrun_pick_s : ∀ (S0 : Stack) (n0 pc0 : ℕ) (st1 : ExecState),
      Runs ops ver script (encodeSmallInt d_s ++ ByteArray.mk #[OP_PICK])
        (mkSt S0 n0 pc0 pb) st1 ↔
      ∃ x, S0[d_s]? = some x ∧ n0 + 1 ≤ MAX_OPS ∧ S0.length + 1 ≤ MAX_STACK ∧
        st1 = mkSt (x :: S0) (n0 + 1) (pc0 + (encodeSmallInt d_s).size + 1) pb := by
    intro S0 n0 pc0 st1
    rw [runs_iff_of_parse (parse_append' (parse_num hs) (parse_ops [OP_PICK] (by decide)) rfl)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalOps_cons,
      evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right]
    constructor
    · rintro ⟨st0, h1, h2⟩
      obtain ⟨hn0, hlen0, rfl⟩ := (step_num_iff hs).mp h1
      obtain ⟨y, R, d, x, hcons, hdec, hx, hn1, hlen1, rfl⟩ := step_pick_iff.mp h2
      cases hcons; rw [hdecs] at hdec
      have hd_eq : d = d_s := by have := Option.some.inj hdec; omega
      subst hd_eq
      exact ⟨x, hx, hn1, hlen1, rfl⟩
    · rintro ⟨x, hx, hn1, hlen1, rfl⟩
      exact ⟨mkSt (encodeNum (d_s : ℤ) :: S0) n0 (pc0 + (encodeSmallInt d_s).size) pb,
        (step_num_iff hs).mpr ⟨by omega, hlen1, rfl⟩,
        step_pick_iff.mpr ⟨encodeNum (d_s : ℤ), S0, d_s, x, rfl, hdecs, hx, hn1, hlen1, rfl⟩⟩
  have hrun_tail : ∀ (Sigma : ByteArray) (S0 : Stack) (n0 pc0 : ℕ) (st1 : ExecState),
      Runs ops ver script (encodeSmallInt d_a ++ ByteArray.mk #[OP_PICK, OP_CHECKSIGVERIFY])
        (mkSt (Sigma :: S0) n0 pc0 pb) st1 ↔
      ∃ A, (Sigma :: S0)[d_a]? = some A ∧
        checkSig ops ver (singleSigScriptCode ver script pb Sigma) Sigma A = some true ∧
        n0 + 2 ≤ MAX_OPS ∧ S0.length + 2 ≤ MAX_STACK ∧
        st1 = mkSt S0 (n0 + 2) (pc0 + (encodeSmallInt d_a).size + 2) pb := by
    intro Sigma S0 n0 pc0 st1
    rw [runs_iff_of_parse (parse_append' (parse_num ha)
      (parse_ops [OP_PICK, OP_CHECKSIGVERIFY] (by decide)) rfl)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalOps_cons,
      evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right]
    constructor
    · rintro ⟨st0, h1, st2, h2, h3⟩
      obtain ⟨hn0, hlen0, rfl⟩ := (step_num_iff ha).mp h1
      obtain ⟨y, R, d, A, hcons1, hdec, hA, hn1, hlen1, rfl⟩ := step_pick_iff.mp h2
      cases hcons1; rw [hdeca] at hdec
      have hd_eq : d = d_a := by have := Option.some.inj hdec; omega
      subst hd_eq
      obtain ⟨A', Sigma', R', hcons2, hok, hn2, hlen2, rfl⟩ := step_checksigverify_iff.mp h3
      cases hcons2
      exact ⟨A, hA, hok, by omega, by simp at hlen1; omega, mkSt_congr (by omega) (by omega)⟩
    · rintro ⟨A, hA, hok, hn2, hlen2, rfl⟩
      refine ⟨mkSt (encodeNum (d_a : ℤ) :: Sigma :: S0) n0 (pc0 + (encodeSmallInt d_a).size) pb,
        (step_num_iff ha).mpr ⟨by omega, by simp; omega, rfl⟩,
        mkSt (A :: Sigma :: S0) (n0 + 1) (pc0 + (encodeSmallInt d_a).size + 1) pb,
        step_pick_iff.mpr ⟨encodeNum (d_a : ℤ), Sigma :: S0, d_a, A, rfl, hdeca, hA,
          by omega, by simp; omega, rfl⟩,
        step_checksigverify_iff.mpr ⟨A, Sigma, S0, rfl, hok, by omega, by omega,
          mkSt_congr (by omega) (by omega)⟩⟩
  cases sigmaFirst
  · have hsz : (starGate false d_s d_t d_a).size =
        (starSizePickCheck d_t).size + ((encodeSmallInt d_s).size + 1) +
        ((encodeSmallInt d_a).size + 2) := by
      unfold starGate
      simp only [Bool.false_eq_true, ↓reduceIte, ByteArray.size_append]
      rfl
    have hassoc : starGate false d_s d_t d_a =
        (starSizePickCheck d_t ++ (encodeSmallInt d_s ++ ByteArray.mk #[OP_PICK])) ++
        (encodeSmallInt d_a ++ ByteArray.mk #[OP_PICK, OP_CHECKSIGVERIFY]) := by
      unfold starGate
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply byteArray_eq_of_data_eq
      simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rw [hsz]
    conv_lhs => rw [hassoc]
    rw [Runs.append_iff (hp_sp.append hp_pick_s) hp_tail]
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨st2, h12, h3⟩
      rw [Runs.append_iff hp_sp hp_pick_s] at h12
      obtain ⟨st1, h1, h2⟩ := h12
      obtain ⟨T, pk, hT, hpk, hTlt, hokT, hn4, hlen2, rfl⟩ :=
        (runs_starSizePickCheck_iff ht).mp h1
      obtain ⟨Sigma, hS, hn5, -, rfl⟩ := (hrun_pick_s _ _ _ _).mp h2
      obtain ⟨A, hA, hokS, hn7, -, rfl⟩ := (hrun_tail _ _ _ _ _).mp h3
      exact ⟨Sigma, T, A, pk, hS, hT, hA, hpk, hTlt, hokT, hokS, by omega, hlen2,
        mkSt_congr (by omega) (by omega)⟩
    · rintro ⟨Sigma, T, A, pk, hS, hT, hA, hpk, hTlt, hokT, hokS, hn7, hlen2, rfl⟩
      refine ⟨mkSt (Sigma :: S) (n + 5)
        (pc + (starSizePickCheck d_t).size + (encodeSmallInt d_s).size + 1) pb, ?_, ?_⟩
      · rw [Runs.append_iff hp_sp hp_pick_s]
        refine ⟨mkSt S (n + 4) (pc + (starSizePickCheck d_t).size) pb,
          (runs_starSizePickCheck_iff ht).mpr ⟨T, pk, hT, hpk, hTlt, hokT, by omega, hlen2, rfl⟩,
          (hrun_pick_s _ _ _ _).mpr ⟨Sigma, hS, by omega, by omega, mkSt_congr (by omega) (by omega)⟩⟩
      · exact (hrun_tail _ _ _ _ _).mpr
          ⟨A, hA, hokS, by omega, hlen2, mkSt_congr (by omega) (by omega)⟩
  · have hsz : (starGate true d_s d_t d_a).size =
        ((encodeSmallInt d_s).size + 1) + (starSizePickCheck d_t).size +
        ((encodeSmallInt d_a).size + 2) := by
      unfold starGate
      simp only [↓reduceIte, ByteArray.size_append]
      rfl
    have hassoc : starGate true d_s d_t d_a =
        ((encodeSmallInt d_s ++ ByteArray.mk #[OP_PICK]) ++ starSizePickCheck d_t) ++
        (encodeSmallInt d_a ++ ByteArray.mk #[OP_PICK, OP_CHECKSIGVERIFY]) := by
      unfold starGate
      simp only [↓reduceIte]
      apply byteArray_eq_of_data_eq
      simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rw [hsz]
    conv_lhs => rw [hassoc]
    rw [Runs.append_iff (hp_pick_s.append hp_sp) hp_tail]
    simp only [↓reduceIte]
    constructor
    · rintro ⟨st2, h12, h3⟩
      rw [Runs.append_iff hp_pick_s hp_sp] at h12
      obtain ⟨st1, h1, h2⟩ := h12
      obtain ⟨Sigma, hS, hn1, -, rfl⟩ := (hrun_pick_s _ _ _ _).mp h1
      obtain ⟨T, pk, hT, hpk, hTlt, hokT, hn5, hlen3, rfl⟩ :=
        (runs_starSizePickCheck_iff ht).mp h2
      obtain ⟨A, hA, hokS, hn7, -, rfl⟩ := (hrun_tail _ _ _ _ _).mp h3
      exact ⟨Sigma, T, A, pk, hS, hT, hA, hpk, hTlt, hokT, hokS, by omega,
        by simp at hlen3; omega, mkSt_congr (by omega) (by omega)⟩
    · rintro ⟨Sigma, T, A, pk, hS, hT, hA, hpk, hTlt, hokT, hokS, hn7, hlen3, rfl⟩
      refine ⟨mkSt (Sigma :: S) (n + 5)
        (pc + (encodeSmallInt d_s).size + 1 + (starSizePickCheck d_t).size) pb, ?_, ?_⟩
      · rw [Runs.append_iff hp_pick_s hp_sp]
        refine ⟨mkSt (Sigma :: S) (n + 1) (pc + (encodeSmallInt d_s).size + 1) pb,
          (hrun_pick_s _ _ _ _).mpr ⟨Sigma, hS, by omega, by omega, rfl⟩,
          (runs_starSizePickCheck_iff ht).mpr
            ⟨T, pk, hT, hpk, hTlt, hokT, by omega, by simp; omega, mkSt_congr (by omega) (by omega)⟩⟩
      · exact (hrun_tail _ _ _ _ _).mpr
          ⟨A, hA, hokS, by omega, by omega, mkSt_congr (by omega) (by omega)⟩

/-! ### Static consensus op counter (mirroring `src/script.rs::count_ops`) -/

/-- Count non-push ops (`op > 0x60`) plus multisig key counts (`OP_CHECKMULTISIG[VERIFY]`),
matching Bitcoin Core consensus counting and `src/script.rs::count_ops`. -/
def countOpsItemsAux : List ScriptItem → Option ℕ → ℕ
  | [], _ => 0
  | item :: rest, lastSmall =>
    let bare := item.pushData.isNone
    let opInc := if bare && item.opcode > 0x60 then 1 else 0
    let msInc :=
      if bare && (item.opcode == OP_CHECKMULTISIG || item.opcode == OP_CHECKMULTISIGVERIFY) then
        lastSmall.getD MAX_MULTISIG_KEYS
      else 0
    let nextSmall : Option ℕ :=
      if bare && OP_1 ≤ item.opcode && item.opcode ≤ OP_16 then
        some (item.opcode.toNat - 0x50)
      else none
    opInc + msInc + countOpsItemsAux rest nextSmall

/-- Final `lastSmall` state after scanning a list of parsed instructions. -/
def lastSmallAfter : List ScriptItem → Option ℕ → Option ℕ
  | [], lastSmall => lastSmall
  | item :: rest, _ =>
    let bare := item.pushData.isNone
    let nextSmall : Option ℕ :=
      if bare && OP_1 ≤ item.opcode && item.opcode ≤ OP_16 then
        some (item.opcode.toNat - 0x50)
      else none
    lastSmallAfter rest nextSmall

theorem countOpsItemsAux_append (xs ys : List ScriptItem) (s : Option ℕ) :
    countOpsItemsAux (xs ++ ys) s =
      countOpsItemsAux xs s + countOpsItemsAux ys (lastSmallAfter xs s) := by
  induction xs generalizing s with
  | nil => simp [countOpsItemsAux, lastSmallAfter]
  | cons x xs ih =>
    simp only [List.cons_append, countOpsItemsAux, lastSmallAfter, ih, Nat.add_assoc]

theorem lastSmallAfter_append (xs ys : List ScriptItem) (s : Option ℕ) :
    lastSmallAfter (xs ++ ys) s = lastSmallAfter ys (lastSmallAfter xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, lastSmallAfter, ih]

/-- Static consensus op count of a raw Bitcoin Script (`none` if unparseable). -/
def countOpsScript (script : ByteArray) : Option ℕ :=
  (parseScript script).map fun items => countOpsItemsAux items none

end PQSB.Script
