/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Workstream (b) for the 113-commitment `tags-80` lock (`AllBlCllllf`, joins `422`):
* Signed `CScriptNum` decode-of-encode injectivity (`decodeNum_encodeNum_eq_some`) handling
  5-byte overflow rejection;
* Exact block-level operational characterizations (`pin1_inv`, `pin23_inv`, `lookup_inv`,
  `freeLookup_inv`) and forward runs (`pin1_run`, `pin23_run`, `lookup_run`, `freeLookup_run`);
* Stack-length conservation (`tag113_pick_len`) and witness length (`w.length = 44`);
* Ghost provenance over original commitment indices (`GhostPickState`, `ReachableTagsPickBoundary`,
  erasure back to `Runs`), boundary-indexed `≤ 4`-byte prefix invariant, non-mutating `<115> OP_PICK`
  (margin `-1`) handling, and the continuation theorem `missed_original_cannot_finish`;
* Full pick-phase soundness (`tag113_pick_sound : Tag113PickSound`) including out-of-pool variable
  `OP_ROLL` exclusion and decoded witness depths (`picks_from_witness`, allowing nonminimal
  encodings);
* Forward completeness (`tag113_pick_run : Tag113PickRun`).
-/
module

public import PQSB.Script.Tag113PickSpec

@[expose] public section

namespace PQSB.Script

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

local macro "run_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| simp only [evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_swap_and, List.cons.injEq,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ, Nat.cast_inj,
    step_roll_iff, step_pick_iff, step_hash160_iff, step_ripemd160_iff, step_equalverify_iff,
    step_2dup_iff, step_3dup_iff, step_sub_iff, step_abs_iff, $ts,*] at $h:ident)

local macro "run_goal" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_swap_and, List.cons.injEq,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ, Nat.cast_inj,
    step_roll_iff, step_pick_iff, step_hash160_iff, step_ripemd160_iff, step_equalverify_iff,
    step_2dup_iff, step_3dup_iff, step_sub_iff, step_abs_iff, $ts,*])

/-! ### Section 1: `CScriptNum`, `List`, and `takeAtIdx` helpers -/

private theorem decodeNumAux_lt (xs : List UInt8) : decodeNumAux xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [decodeNumAux]
  | cons x xs ih =>
    simp only [decodeNumAux, List.length_cons, pow_succ']
    have hx : x.toNat < 256 := x.toNat_lt
    omega

/-- Any integer whose `encodeNum` fits in 4 bytes has `|v| < 2^31` (overflowing `OP_SUB`/`OP_ABS`
outputs produce 5-byte arrays rejected by any subsequent `decodeNum`). -/
theorem natAbs_lt_of_encodeNum_size_le_four {v : ℤ} (hsz : (encodeNum v).size ≤ 4) :
    v.natAbs < 2 ^ 31 := by
  by_cases hv0 : v = 0
  · subst hv0; norm_num
  · have hne : natToLEBytes v.natAbs ≠ [] := by
      intro h0
      have := (natToLEBytes_nil_iff v.natAbs).mp h0
      omega
    have hrevne : (natToLEBytes v.natAbs).reverse ≠ [] := by simp [hne]
    obtain ⟨last, revInit, hrev⟩ := List.exists_cons_of_ne_nil hrevne
    have hbytes_eq : natToLEBytes v.natAbs = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    have hdec : decodeNumAux revInit.reverse + 256 ^ revInit.length * last.toNat = v.natAbs := by
      have h := decodeNumAux_natToLEBytes v.natAbs
      rw [hbytes_eq, decodeNumAux_append] at h
      simpa [decodeNumAux] using h
    unfold encodeNum at hsz
    simp only [beq_iff_eq, hv0, ↓reduceIte, hrev] at hsz
    by_cases hbit : (last &&& 0x80) != 0
    · simp only [hbit, ↓reduceIte] at hsz
      have hlen : (natToLEBytes v.natAbs).length + 1 ≤ 4 := by
        rw [← byteArray_data_toList_length] at hsz
        simpa using hsz
      have hlt := decodeNumAux_lt (natToLEBytes v.natAbs)
      rw [decodeNumAux_natToLEBytes] at hlt
      have hpow : 256 ^ (natToLEBytes v.natAbs).length ≤ 256 ^ 3 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (256 : ℕ) ^ 3 < 2 ^ 31 := by norm_num
      omega
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hsz
      have hlast_zero : (last &&& 0x80) = 0 := by simpa using hbit
      have hlast_lt128 : last.toNat < 128 := (uint8_and_0x80_eq_zero_iff last).mp hlast_zero
      have hrev_len : revInit.length ≤ 3 := by
        by_cases hneg : v < 0
        · simp only [hneg, ↓reduceIte] at hsz
          rw [← byteArray_data_toList_length] at hsz
          simp at hsz
          omega
        · simp only [hneg, ↓reduceIte] at hsz
          rw [← byteArray_data_toList_length] at hsz
          rw [hbytes_eq] at hsz
          simp at hsz
          omega
      have hlt_low : decodeNumAux revInit.reverse < 256 ^ revInit.length := by
        simpa using decodeNumAux_lt revInit.reverse
      have hpow : 256 ^ revInit.length ≤ 256 ^ 3 :=
        Nat.pow_le_pow_right (by norm_num) hrev_len
      have hmul : 256 ^ revInit.length * last.toNat ≤ 256 ^ revInit.length * 127 :=
        Nat.mul_le_mul_left _ (by omega)
      have hbound : 128 * 256 ^ 3 = 2 ^ 31 := by norm_num
      nlinarith

/-- Decoding an `encodeNum v` succeeds only with value `v` itself. -/
theorem decodeNum_encodeNum_eq_some {v d : ℤ} (h : decodeNum (encodeNum v) = some d) :
    d = v := by
  have hv := natAbs_lt_of_encodeNum_size_le_four (decodeNum_size_le_four h)
  have hrt := decodeNum_encodeNum_int hv
  rw [hrt] at h
  exact (Option.some.inj h).symm

theorem int_abs_ite_eq_natAbs (a : ℤ) :
    (if a < 0 then -a else a) = (a.natAbs : ℤ) := by
  omega

theorem takeAtIdx_eq_some_iff {α : Type*} {pool : List α} {idx : ℤ} {e : α} {p' : List α} :
    PQSB.takeAtIdx pool idx = some (e, p') ↔
      ∃ k : ℕ, idx = (k : ℤ) ∧ pool[k]? = some e ∧ p' = pool.eraseIdx k := by
  unfold PQSB.takeAtIdx
  constructor
  · intro h
    split_ifs at h with hnn
    cases hget : pool[idx.toNat]? with
    | none => simp [hget] at h
    | some t =>
      simp only [hget, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨idx.toNat, (Int.toNat_of_nonneg hnn).symm, hget, rfl⟩
  · rintro ⟨k, rfl, hget, rfl⟩
    simp [Int.natCast_nonneg k, hget]

theorem getElem?_app3_mid {α : Type*} {U M T : List α} {d : ℕ}
    (hlo : U.length ≤ d) (hhi : d < U.length + M.length) :
    (U ++ M ++ T)[d]? = M[d - U.length]? := by
  rw [List.append_assoc, List.getElem?_append_right hlo, List.getElem?_append_left (by omega)]

theorem getElem?_app3_right {α : Type*} {U M T : List α} {d : ℕ}
    (hge : U.length + M.length ≤ d) :
    (U ++ M ++ T)[d]? = T[d - (U.length + M.length)]? := by
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append]

theorem eraseIdx_app3_mid {α : Type*} {U M T : List α} {d : ℕ}
    (hlo : U.length ≤ d) (hhi : d < U.length + M.length) :
    (U ++ M ++ T).eraseIdx d = U ++ M.eraseIdx (d - U.length) ++ T := by
  rw [List.append_assoc, List.eraseIdx_append_of_length_le hlo,
    List.eraseIdx_append_of_lt_length (by omega), ← List.append_assoc]

theorem eraseIdx_app3_right {α : Type*} {U M T : List α} {d : ℕ}
    (hge : U.length + M.length ≤ d) :
    (U ++ M ++ T).eraseIdx d = U ++ M ++ T.eraseIdx (d - (U.length + M.length)) := by
  rw [List.eraseIdx_append_of_length_le (by simp; omega)]
  simp only [List.length_append]

/-- Explicit 44-item layout of a `tags-80` witness stack. -/
def wit44 (w : List ByteArray) : List ByteArray :=
  [tagWitNum w 0, tagWitB w 0, tagWitH w 0, tagWitA w 0, tagWitT w 0,
   tagWitNum w 1, tagWitB w 1, tagWitH w 1, tagWitA w 1, tagWitT w 1,
   tagWitNum w 2, tagWitB w 2, tagWitH w 2, tagWitA w 2, tagWitT w 2,
   tagWitNum w 3, tagWitB w 3, tagWitH w 3, tagWitA w 3, tagWitT w 3,
   tagWitNum w 4, tagWitB w 4, tagWitH w 4, tagWitA w 4, tagWitT w 4,
   tagWitNum w 5, tagWitB w 5, tagWitH w 5, tagWitA w 5, tagWitT w 5,
   tagWitNum w 6, tagWitB w 6, tagWitH w 6, tagWitA w 6, tagWitT w 6,
   tagWitNum w 7, tagWitB w 7, tagWitH w 7, tagWitA w 7, tagWitT w 7,
   tagWitTag w 2, tagWitTag w 1, tagWitTag w 0, tagWitOrdSig w]

theorem list_eq_wit44 {w : List ByteArray} (hw : w.length = 44) : w = wit44 w := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 44
  · have hget : w[i]? = some (w.getD i ByteArray.empty) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hget]
    interval_cases i <;> rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [wit44]; omega)]

theorem witGroups_zero_eight_ord (w : List ByteArray) :
    witGroups 0 w 0 8 ++ [tagWitOrdSig w] =
    [tagWitB w 0, tagWitH w 0, tagWitA w 0, tagWitT w 0,
     tagWitB w 1, tagWitH w 1, tagWitA w 1, tagWitT w 1,
     tagWitB w 2, tagWitH w 2, tagWitA w 2, tagWitT w 2,
     tagWitB w 3, tagWitH w 3, tagWitA w 3, tagWitT w 3,
     tagWitB w 4, tagWitH w 4, tagWitA w 4, tagWitT w 4,
     tagWitB w 5, tagWitH w 5, tagWitA w 5, tagWitT w 5,
     tagWitB w 6, tagWitH w 6, tagWitA w 6, tagWitT w 6,
     tagWitB w 7, tagWitH w 7, tagWitA w 7, tagWitT w 7,
     tagWitOrdSig w] := rfl

/-- Witness tail after Pin 1 removes `w_6, w_1, w_0, tag_0` (40 items). -/
def witT1 (w : List ByteArray) : List ByteArray :=
  [tagWitB w 0, tagWitH w 0, tagWitA w 0, tagWitT w 0,
   tagWitB w 1, tagWitH w 1, tagWitA w 1, tagWitT w 1,
   tagWitNum w 2, tagWitB w 2, tagWitH w 2, tagWitA w 2, tagWitT w 2,
   tagWitNum w 3, tagWitB w 3, tagWitH w 3, tagWitA w 3, tagWitT w 3,
   tagWitNum w 4, tagWitB w 4, tagWitH w 4, tagWitA w 4, tagWitT w 4,
   tagWitNum w 5, tagWitB w 5, tagWitH w 5, tagWitA w 5, tagWitT w 5,
   tagWitB w 6, tagWitH w 6, tagWitA w 6, tagWitT w 6,
   tagWitNum w 7, tagWitB w 7, tagWitH w 7, tagWitA w 7, tagWitT w 7,
   tagWitTag w 2, tagWitTag w 1, tagWitOrdSig w]

/-- Witness tail after Pin 2 removes `w_5, w_2, tag_1` (37 items). -/
def witT2 (w : List ByteArray) : List ByteArray :=
  [tagWitB w 0, tagWitH w 0, tagWitA w 0, tagWitT w 0,
   tagWitB w 1, tagWitH w 1, tagWitA w 1, tagWitT w 1,
   tagWitB w 2, tagWitH w 2, tagWitA w 2, tagWitT w 2,
   tagWitNum w 3, tagWitB w 3, tagWitH w 3, tagWitA w 3, tagWitT w 3,
   tagWitNum w 4, tagWitB w 4, tagWitH w 4, tagWitA w 4, tagWitT w 4,
   tagWitB w 5, tagWitH w 5, tagWitA w 5, tagWitT w 5,
   tagWitB w 6, tagWitH w 6, tagWitA w 6, tagWitT w 6,
   tagWitNum w 7, tagWitB w 7, tagWitH w 7, tagWitA w 7, tagWitT w 7,
   tagWitTag w 2, tagWitOrdSig w]

/-- Witness tail after Pin 3 removes `w_4, w_3, tag_2` (34 items). -/
def witT3 (w : List ByteArray) : List ByteArray :=
  [tagWitB w 0, tagWitH w 0, tagWitA w 0, tagWitT w 0,
   tagWitB w 1, tagWitH w 1, tagWitA w 1, tagWitT w 1,
   tagWitB w 2, tagWitH w 2, tagWitA w 2, tagWitT w 2,
   tagWitB w 3, tagWitH w 3, tagWitA w 3, tagWitT w 3,
   tagWitB w 4, tagWitH w 4, tagWitA w 4, tagWitT w 4,
   tagWitB w 5, tagWitH w 5, tagWitA w 5, tagWitT w 5,
   tagWitB w 6, tagWitH w 6, tagWitA w 6, tagWitT w 6,
   tagWitNum w 7, tagWitB w 7, tagWitH w 7, tagWitA w 7, tagWitT w 7,
   tagWitOrdSig w]

theorem wit44_to_T1 (w : List ByteArray) :
    ((((wit44 w).eraseIdx 30).eraseIdx 5).eraseIdx 0).eraseIdx 39 = witT1 w := rfl

theorem witT1_to_T2 (w : List ByteArray) :
    (((witT1 w).eraseIdx 23).eraseIdx 8).eraseIdx 36 = witT2 w := rfl

theorem witT2_to_T3 (w : List ByteArray) :
    (((witT2 w).eraseIdx 17).eraseIdx 12).eraseIdx 33 = witT3 w := rfl

theorem witT3_to_gates (w : List ByteArray) :
    (witT3 w).eraseIdx 28 = witGroups 0 w 0 8 ++ [tagWitOrdSig w] := rfl

/-! ### Section 2: Block parsing and operational characterizations -/

/-- Shared bytecode template for `tag113Pin2` (`134, 120, 149`) and `tag113Pin3` (`127, 123, 145`). -/
def tag113Pin23 (d1 d2 dTag : ℕ) : ByteArray :=
  encodeSmallInt d1 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt d2 ++ ByteArray.mk #[OP_ROLL, OP_2DUP, OP_SUB, OP_ABS, OP_ROLL] ++
  encodeSmallInt dTag ++ ByteArray.mk #[OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY]

theorem tag113Pin2_eq : tag113Pin2 = tag113Pin23 134 120 149 := rfl
theorem tag113Pin3_eq : tag113Pin3 = tag113Pin23 127 123 145 := rfl

theorem parse_tag113Pin1 :
    parseScript tag113Pin1 = some
      [numItem 143, opItem OP_ROLL, numItem 119, opItem OP_ROLL, numItem 115, opItem OP_ROLL,
       opItem OP_3DUP, opItem OP_SUB, opItem OP_SUB, opItem OP_ROLL, numItem 155,
       opItem OP_ROLL, opItem OP_RIPEMD160, opItem OP_EQUALVERIFY] := by
  unfold tag113Pin1
  exact parse_append' (parse_append' (parse_append' (parse_append' (parse_append' (parse_append'
    (parse_append' (parse_num (by omega)) (parse_ops [OP_ROLL] (by decide)) rfl)
    (parse_num (by omega)) rfl)
    (parse_ops [OP_ROLL] (by decide)) rfl)
    (parse_num (by omega)) rfl)
    (parse_ops [OP_ROLL, OP_3DUP, OP_SUB, OP_SUB, OP_ROLL] (by decide)) rfl)
    (parse_num (by omega)) rfl)
    (parse_ops [OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY] (by decide)) rfl

theorem parse_tag113Pin23 {d1 d2 dTag : ℕ} (h1 : d1 < 2 ^ 31) (h2 : d2 < 2 ^ 31)
    (hT : dTag < 2 ^ 31) :
    parseScript (tag113Pin23 d1 d2 dTag) = some
      [numItem d1, opItem OP_ROLL, numItem d2, opItem OP_ROLL, opItem OP_2DUP, opItem OP_SUB,
       opItem OP_ABS, opItem OP_ROLL, numItem dTag, opItem OP_ROLL, opItem OP_RIPEMD160,
       opItem OP_EQUALVERIFY] := by
  unfold tag113Pin23
  exact parse_append' (parse_append' (parse_append' (parse_append' (parse_append'
    (parse_num h1) (parse_ops [OP_ROLL] (by decide)) rfl)
    (parse_num h2) rfl)
    (parse_ops [OP_ROLL, OP_2DUP, OP_SUB, OP_ABS, OP_ROLL] (by decide)) rfl)
    (parse_num hT) rfl)
    (parse_ops [OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY] (by decide)) rfl

theorem parse_tag113Lookup {d : ℕ} (hd : d < 2 ^ 31) :
    parseScript (tag113Lookup d) = some
      [opItem OP_ROLL, numItem d, opItem OP_PICK, opItem OP_HASH160, opItem OP_EQUALVERIFY] := by
  unfold tag113Lookup
  exact parse_append' (parse_append' (parse_ops [OP_ROLL] (by decide)) (parse_num hd) rfl)
    (parse_ops [OP_PICK, OP_HASH160, OP_EQUALVERIFY] (by decide)) rfl

theorem parse_tag113FreeLookup :
    parseScript tag113FreeLookup = some
      [numItem 131, opItem OP_ROLL, opItem OP_ROLL, numItem 132, opItem OP_PICK,
       opItem OP_HASH160, opItem OP_EQUALVERIFY] := by
  unfold tag113FreeLookup
  exact parse_append' (parse_append' (parse_append' (parse_num (by omega))
    (parse_ops [OP_ROLL, OP_ROLL] (by decide)) rfl)
    (parse_num (by omega)) rfl)
    (parse_ops [OP_PICK, OP_HASH160, OP_EQUALVERIFY] (by decide)) rfl

/-- Operational inversion for `tag113Pin1`. -/
theorem pin1_inv {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script tag113Pin1 (mkSt S n pc pb) st') :
    ∃ x7 x1 x0 a0 a1 a6, ∃ d : ℕ, ∃ X tag,
      S[143]? = some x7 ∧
      (S.eraseIdx 143)[118]? = some x1 ∧
      ((S.eraseIdx 143).eraseIdx 118)[113]? = some x0 ∧
      decodeNum x0 = some a0 ∧ decodeNum x1 = some a1 ∧ decodeNum x7 = some a6 ∧
      (d : ℤ) = a6 - a1 + a0 ∧
      let S3 := x0 :: x1 :: x7 :: (((S.eraseIdx 143).eraseIdx 118).eraseIdx 113)
      S3[d]? = some X ∧
      (S3.eraseIdx d)[154]? = some tag ∧
      ops.ripemd160 tag = X ∧
      st' = mkSt ((S3.eraseIdx d).eraseIdx 154) (n + 10) (pc + tag113Pin1.size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse parse_tag113Pin1] at hrun
  have h143 := decodeNum_encodeNum_nat (n := 143) (by omega)
  have h119 := decodeNum_encodeNum_nat (n := 119) (by omega)
  have h115 := decodeNum_encodeNum_nat (n := 115) (by omega)
  have h155 := decodeNum_encodeNum_nat (n := 155) (by omega)
  run_simp [step_num_iff (show 143 < 2 ^ 31 by omega), step_num_iff (show 119 < 2 ^ 31 by omega),
    step_num_iff (show 115 < 2 ^ 31 by omega), step_num_iff (show 155 < 2 ^ 31 by omega),
    h143, h119, h115, h155] at hrun
  obtain ⟨-, -, x7, hx7, -, -, -, -, x1, hx1, -, -, -, -, x0, hx0, -, -, -, -,
    a0, ha0, a1, ha1, -, -, aSub, haSub, a6, ha6, -, -, d, hd, X, hX, -, -,
    -, -, tag, htag, -, -, -, -, hR, -, -, rfl⟩ := hrun
  have hSub_eq : aSub = a1 - a0 := decodeNum_encodeNum_eq_some haSub
  subst hSub_eq
  have hd_eq : (d : ℤ) = a6 - (a1 - a0) := decodeNum_encodeNum_eq_some hd
  exact ⟨x7, x1, x0, a0, a1, a6, d, X, tag, hx7, hx1, hx0, ha0, ha1, ha6, by omega,
    hX, htag, hR, mkSt_congr (by omega) hpc⟩

/-- Operational inversion for `tag113Pin23` (`tag113Pin2` and `tag113Pin3`). -/
theorem pin23_inv {d1 d2 dTag : ℕ} (hd1 : d1 < 2 ^ 31) (hd2 : 1 ≤ d2) (hd2' : d2 < 2 ^ 31)
    (hdT : 1 ≤ dTag) (hdT' : dTag < 2 ^ 31) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tag113Pin23 d1 d2 dTag) (mkSt S n pc pb) st') :
    ∃ xHi xLo aLo aHi, ∃ d : ℕ, ∃ X tag,
      S[d1]? = some xHi ∧
      (S.eraseIdx d1)[d2 - 1]? = some xLo ∧
      decodeNum xLo = some aLo ∧ decodeNum xHi = some aHi ∧
      (d : ℤ) = ((aHi - aLo).natAbs : ℤ) ∧
      let S2 := xLo :: xHi :: ((S.eraseIdx d1).eraseIdx (d2 - 1))
      S2[d]? = some X ∧
      (S2.eraseIdx d)[dTag - 1]? = some tag ∧
      ops.ripemd160 tag = X ∧
      st' = mkSt ((S2.eraseIdx d).eraseIdx (dTag - 1))
        (n + 9) (pc + (tag113Pin23 d1 d2 dTag).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_tag113Pin23 hd1 hd2' hdT')] at hrun
  obtain ⟨k2, rfl⟩ : ∃ k2, d2 = k2 + 1 := ⟨d2 - 1, by omega⟩
  obtain ⟨kT, rfl⟩ : ∃ kT, dTag = kT + 1 := ⟨dTag - 1, by omega⟩
  have hdec1 := decodeNum_encodeNum_nat hd1
  have hdec2 := decodeNum_encodeNum_nat hd2'
  have hdecT := decodeNum_encodeNum_nat hdT'
  run_simp [step_num_iff hd1, step_num_iff hd2', step_num_iff hdT', hdec1, hdec2, hdecT] at hrun
  obtain ⟨-, -, xHi, hxHi, -, -, -, -, xLo, hxLo, -, -, -, -, aLo, haLo, aHi, haHi, -, -,
    aSub, haSub, -, -, d, hd, X, hX, -, -, -, -, tag, htag, -, -, -, -, hR, -, -, rfl⟩ := hrun
  have hSub_eq : aSub = aHi - aLo := decodeNum_encodeNum_eq_some haSub
  subst hSub_eq
  have hd_eq : (d : ℤ) = (if aHi - aLo < 0 then -(aHi - aLo) else aHi - aLo) :=
    decodeNum_encodeNum_eq_some hd
  rw [int_abs_ite_eq_natAbs] at hd_eq
  simp only [Nat.add_sub_cancel]
  exact ⟨xHi, xLo, aLo, aHi, d, X, tag, hxHi, hxLo, haLo, haHi, hd_eq, hX, htag, hR,
    mkSt_congr (by omega) hpc⟩

/-- Operational inversion for `tag113Lookup dPick`. Note that `<dPick> OP_PICK` does not mutate the
stack beneath `X`, even when `dPick - 1` lands inside the pool (margin `-1` at `dPick = 115`). -/
theorem lookup_inv {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tag113Lookup dPick) (mkSt S n pc pb) st') :
    ∃ y R, ∃ d : ℕ, ∃ X H,
      S = y :: R ∧ decodeNum y = some (d : ℤ) ∧
      R[d]? = some X ∧ (R.eraseIdx d)[dPick - 1]? = some H ∧
      ops.hash160 H = X ∧
      st' = mkSt (R.eraseIdx d) (n + 4) (pc + (tag113Lookup dPick).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_tag113Lookup hhi)] at hrun
  obtain ⟨kP, rfl⟩ : ∃ kP, dPick = kP + 1 := ⟨dPick - 1, by omega⟩
  have hdec := decodeNum_encodeNum_nat hhi
  run_simp [step_num_iff hhi, hdec] at hrun
  obtain ⟨y, R, rfl, d, hd, X, hX, -, -, -, -, H, hH, -, -, -, -, hHash, -, -, rfl⟩ := hrun
  simp only [Nat.add_sub_cancel]
  exact ⟨y, R, d, X, H, rfl, hd, hX, hH, hHash, mkSt_congr (by omega) hpc⟩

/-- Operational inversion for `tag113FreeLookup` (position 7). -/
theorem freeLookup_inv {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script tag113FreeLookup (mkSt S n pc pb) st') :
    ∃ y, ∃ d : ℕ, ∃ X H,
      S[131]? = some y ∧ decodeNum y = some (d : ℤ) ∧
      (S.eraseIdx 131)[d]? = some X ∧ ((S.eraseIdx 131).eraseIdx d)[131]? = some H ∧
      ops.hash160 H = X ∧
      st' = mkSt ((S.eraseIdx 131).eraseIdx d) (n + 5) (pc + tag113FreeLookup.size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse parse_tag113FreeLookup] at hrun
  have h131 := decodeNum_encodeNum_nat (n := 131) (by omega)
  have h132 := decodeNum_encodeNum_nat (n := 132) (by omega)
  run_simp [step_num_iff (show 131 < 2 ^ 31 by omega), step_num_iff (show 132 < 2 ^ 31 by omega),
    h131, h132] at hrun
  obtain ⟨-, -, y, hy, -, -, d, hd, X, hX, -, -, -, -, H, hH, -, -, -, -, hHash, -, -, rfl⟩ := hrun
  exact ⟨y, d, X, H, hy, hd, hX, hH, hHash, mkSt_congr (by omega) hpc⟩

/-! ### Section 2b: Forward runs for the 4 block shapes -/

private theorem pin1_run {S : Stack} {n pc pb : ℕ} {x7 x1 x0 X tag : ByteArray}
    {a0 a1 a6 : ℤ} {d : ℕ}
    (hx7 : S[143]? = some x7)
    (hx1 : (S.eraseIdx 143)[118]? = some x1)
    (hx0 : ((S.eraseIdx 143).eraseIdx 118)[113]? = some x0)
    (ha0 : decodeNum x0 = some a0) (ha1 : decodeNum x1 = some a1) (ha6 : decodeNum x7 = some a6)
    (hsub1 : (a1 - a0).natAbs < 2 ^ 31) (hd_eq : a6 - (a1 - a0) = (d : ℤ))
    (hd_lt : d < 2 ^ 31)
    (hX : (x0 :: x1 :: x7 :: (((S.eraseIdx 143).eraseIdx 118).eraseIdx 113))[d]? = some X)
    (htag : ((x0 :: x1 :: x7 :: (((S.eraseIdx 143).eraseIdx 118).eraseIdx 113)).eraseIdx d)[154]?
      = some tag)
    (hR : ops.ripemd160 tag = X)
    (hn : n + 10 ≤ MAX_OPS) (hlen : S.length + 3 ≤ MAX_STACK) :
    Runs ops ver script tag113Pin1 (mkSt S n pc pb)
      (mkSt (((x0 :: x1 :: x7 :: (((S.eraseIdx 143).eraseIdx 118).eraseIdx 113)).eraseIdx d).eraseIdx
        154) (n + 10) (pc + tag113Pin1.size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + (encodeSmallInt 143).size + 1 + (encodeSmallInt 119).size + 1 +
    (encodeSmallInt 115).size + 1 + 1 + 1 + 1 + 1 + (encodeSmallInt 155).size + 1 + 1 + 1, ?_⟩
  rw [runs_iff_of_parse parse_tag113Pin1]
  have h143 := decodeNum_encodeNum_nat (n := 143) (by omega)
  have h119 := decodeNum_encodeNum_nat (n := 119) (by omega)
  have h115 := decodeNum_encodeNum_nat (n := 115) (by omega)
  have h155 := decodeNum_encodeNum_nat (n := 155) (by omega)
  have hsubDec := decodeNum_encodeNum_int hsub1
  have hdDec : decodeNum (encodeNum (a6 - (a1 - a0))) = some (d : ℤ) := by
    rw [hd_eq]; exact decodeNum_encodeNum_nat hd_lt
  have e1 := length_eraseIdx_of_getElem? hx7
  have e2 := length_eraseIdx_of_getElem? hx1
  have e3 := length_eraseIdx_of_getElem? hx0
  have e4 := length_eraseIdx_of_getElem? hX
  have e5 := length_eraseIdx_of_getElem? htag
  have hS3len : (x0 :: x1 :: x7 :: (((S.eraseIdx 143).eraseIdx 118).eraseIdx 113)).length = S.length := by
    simp only [List.length_cons]; omega
  run_goal [step_num_iff (show 143 < 2 ^ 31 by omega), step_num_iff (show 119 < 2 ^ 31 by omega),
    step_num_iff (show 115 < 2 ^ 31 by omega), step_num_iff (show 155 < 2 ^ 31 by omega),
    h143, h119, h115, h155]
  refine ⟨by omega, by omega, x7, hx7, by omega, by omega, by omega, by simp only [List.length_cons]; omega,
    x1, hx1, by omega, by simp only [List.length_cons]; omega, by omega, by simp only [List.length_cons]; omega,
    x0, hx0, by omega, by simp only [List.length_cons]; omega, by omega, by omega,
    a0, ha0, a1, ha1, by omega, by simp only [List.length_cons]; omega,
    a1 - a0, hsubDec, a6, ha6, by omega, by omega,
    d, hdDec, X, hX, by omega, by omega, by omega, by simp only [List.length_cons]; omega,
    tag, htag, by omega, by simp only [List.length_cons]; omega, by omega, by simp only [List.length_cons]; omega,
    hR, by omega, by omega, mkSt_congr (by omega) rfl⟩

private theorem pin23_run {d1 d2 dTag : ℕ} (hd1 : d1 < 2 ^ 31) (hd2 : 1 ≤ d2) (hd2' : d2 < 2 ^ 31)
    (hdT : 1 ≤ dTag) (hdT' : dTag < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {xHi xLo X tag : ByteArray} {aLo aHi : ℤ} {d : ℕ}
    (hxHi : S[d1]? = some xHi)
    (hxLo : (S.eraseIdx d1)[d2 - 1]? = some xLo)
    (haLo : decodeNum xLo = some aLo) (haHi : decodeNum xHi = some aHi)
    (hsub : (aHi - aLo).natAbs < 2 ^ 31) (hd_eq : (aHi - aLo).natAbs = d)
    (hX : (xLo :: xHi :: ((S.eraseIdx d1).eraseIdx (d2 - 1)))[d]? = some X)
    (htag : ((xLo :: xHi :: ((S.eraseIdx d1).eraseIdx (d2 - 1))).eraseIdx d)[dTag - 1]? = some tag)
    (hR : ops.ripemd160 tag = X)
    (hn : n + 9 ≤ MAX_OPS) (hlen : S.length + 2 ≤ MAX_STACK) :
    Runs ops ver script (tag113Pin23 d1 d2 dTag) (mkSt S n pc pb)
      (mkSt (((xLo :: xHi :: ((S.eraseIdx d1).eraseIdx (d2 - 1))).eraseIdx d).eraseIdx (dTag - 1))
        (n + 9) (pc + (tag113Pin23 d1 d2 dTag).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + (encodeSmallInt d1).size + 1 + (encodeSmallInt d2).size + 1 + 1 + 1 + 1 + 1 +
    (encodeSmallInt dTag).size + 1 + 1 + 1, ?_⟩
  rw [runs_iff_of_parse (parse_tag113Pin23 hd1 hd2' hdT')]
  obtain ⟨k2, rfl⟩ : ∃ k2, d2 = k2 + 1 := ⟨d2 - 1, by omega⟩
  obtain ⟨kT, rfl⟩ : ∃ kT, dTag = kT + 1 := ⟨dTag - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hxLo hX htag ⊢
  have hdec1 := decodeNum_encodeNum_nat hd1
  have hdec2 := decodeNum_encodeNum_nat hd2'
  have hdecT := decodeNum_encodeNum_nat hdT'
  have hsubDec := decodeNum_encodeNum_int hsub
  have hdDec : decodeNum (encodeNum (if aHi - aLo < 0 then -(aHi - aLo) else aHi - aLo)) =
      some (d : ℤ) := by
    rw [int_abs_ite_eq_natAbs, hd_eq]
    exact decodeNum_encodeNum_nat (by omega)
  have e1 := length_eraseIdx_of_getElem? hxHi
  have e2 := length_eraseIdx_of_getElem? hxLo
  have e3 := length_eraseIdx_of_getElem? hX
  have e4 := length_eraseIdx_of_getElem? htag
  have hS2len : (xLo :: xHi :: ((S.eraseIdx d1).eraseIdx k2)).length = S.length := by
    simp only [List.length_cons]; omega
  run_goal [step_num_iff hd1, step_num_iff hd2', step_num_iff hdT', hdec1, hdec2, hdecT]
  refine ⟨by omega, by omega, xHi, hxHi, by omega, by omega, by omega, by simp only [List.length_cons]; omega,
    xLo, hxLo, by omega, by simp only [List.length_cons]; omega, by omega, by omega,
    aLo, haLo, aHi, haHi, by omega, by simp only [List.length_cons]; omega,
    aHi - aLo, hsubDec, by omega, by omega,
    d, hdDec, X, hX, by omega, by omega, by omega, by simp only [List.length_cons]; omega,
    tag, htag, by omega, by simp only [List.length_cons]; omega, by omega, by simp only [List.length_cons]; omega,
    hR, by omega, by omega, mkSt_congr (by omega) rfl⟩

private theorem lookup_run {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {y X H : ByteArray} {R : Stack} {n pc pb d : ℕ}
    (hd : decodeNum y = some (d : ℤ))
    (hX : R[d]? = some X) (hH : (R.eraseIdx d)[dPick - 1]? = some H)
    (hHash : ops.hash160 H = X)
    (hn : n + 4 ≤ MAX_OPS) (hlen : R.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (tag113Lookup dPick) (mkSt (y :: R) n pc pb)
      (mkSt (R.eraseIdx d) (n + 4) (pc + (tag113Lookup dPick).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + 1 + (encodeSmallInt dPick).size + 1 + 1 + 1, ?_⟩
  rw [runs_iff_of_parse (parse_tag113Lookup hhi)]
  obtain ⟨kP, rfl⟩ : ∃ kP, dPick = kP + 1 := ⟨dPick - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hH
  have hdec := decodeNum_encodeNum_nat hhi
  have e1 := length_eraseIdx_of_getElem? hX
  run_goal [step_num_iff hhi, hdec]
  refine ⟨d, hd, X, hX, by omega, by omega, by omega, by simp only [List.length_cons]; omega,
    H, hH, by omega, by simp only [List.length_cons]; omega, by omega, by simp only [List.length_cons]; omega,
    hHash, by omega, by omega, mkSt_congr (by omega) rfl⟩

private theorem freeLookup_run {S : Stack} {n pc pb d : ℕ} {y X H : ByteArray}
    (hy : S[131]? = some y) (hd : decodeNum y = some (d : ℤ))
    (hX : (S.eraseIdx 131)[d]? = some X)
    (hH : ((S.eraseIdx 131).eraseIdx d)[131]? = some H)
    (hHash : ops.hash160 H = X)
    (hn : n + 5 ≤ MAX_OPS) (hlen : S.length + 1 ≤ MAX_STACK) :
    Runs ops ver script tag113FreeLookup (mkSt S n pc pb)
      (mkSt ((S.eraseIdx 131).eraseIdx d) (n + 5) (pc + tag113FreeLookup.size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + (encodeSmallInt 131).size + 1 + 1 + (encodeSmallInt 132).size + 1 + 1 + 1, ?_⟩
  rw [runs_iff_of_parse parse_tag113FreeLookup]
  have h131 := decodeNum_encodeNum_nat (n := 131) (by omega)
  have h132 := decodeNum_encodeNum_nat (n := 132) (by omega)
  have e1 := length_eraseIdx_of_getElem? hy
  have e2 := length_eraseIdx_of_getElem? hX
  run_goal [step_num_iff (show 131 < 2 ^ 31 by omega), step_num_iff (show 132 < 2 ^ 31 by omega),
    h131, h132]
  refine ⟨by omega, by omega, y, hy, by omega, by omega, d, hd, X, hX, by omega, by omega,
    by omega, by simp only [List.length_cons]; omega, H, hH, by omega,
    by simp only [List.length_cons]; omega, by omega, by simp only [List.length_cons]; omega,
    hHash, by omega, by omega, mkSt_congr (by omega) rfl⟩

/-! ### Section 3: Pick-phase block list, length conservation, and witness length -/

/-- The 11 ordered blocks of `tag113PickPhase`. -/
def tag113PickBlocks : List ByteArray :=
  [tag113Pin1, tag113Lookup 115, tag113Lookup 117, tag113Pin2, tag113Lookup 120,
   tag113Pin3, tag113Lookup 123, tag113Lookup 125, tag113Lookup 127, tag113Lookup 129,
   tag113FreeLookup]

theorem tag113PickPhase_eq_concat : tag113PickPhase = concatBytes tag113PickBlocks := rfl

/-- Prefix of `tag113PickPhase` consisting of the first `phase.val` blocks (`0..11`). -/
def tag113PickPrefix (phase : Fin 12) : ByteArray :=
  concatBytes (tag113PickBlocks.take phase.val)

/-- Suffix of `tag113PickPhase` consisting of the remaining `11 - phase.val` blocks. -/
def tag113PickSuffix (phase : Fin 12) : ByteArray :=
  concatBytes (tag113PickBlocks.drop phase.val)

/-- The `k`-th block of `tag113PickPhase`. -/
def tag113PickBlock (k : Fin 11) : ByteArray :=
  tag113PickBlocks[k.val]'(by simp [tag113PickBlocks])

theorem parses_tag113PickBlock (k : Fin 11) : Parses (tag113PickBlock k) := by
  fin_cases k
  · exact parses_tag113Pin1
  · exact parses_tag113Lookup (by omega)
  · exact parses_tag113Lookup (by omega)
  · exact parses_tag113Pin2
  · exact parses_tag113Lookup (by omega)
  · exact parses_tag113Pin3
  · exact parses_tag113Lookup (by omega)
  · exact parses_tag113Lookup (by omega)
  · exact parses_tag113Lookup (by omega)
  · exact parses_tag113Lookup (by omega)
  · exact parses_tag113FreeLookup

theorem parses_mem_tag113PickBlocks {s : ByteArray} (hs : s ∈ tag113PickBlocks) : Parses s := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have hi' : i < 11 := by simpa [tag113PickBlocks] using hi
  exact parses_tag113PickBlock ⟨i, hi'⟩

theorem parses_tag113PickPrefix (phase : Fin 12) : Parses (tag113PickPrefix phase) :=
  parses_concatBytes fun _ hs => parses_mem_tag113PickBlocks (List.mem_of_mem_take hs)

theorem parses_tag113PickSuffix (phase : Fin 12) : Parses (tag113PickSuffix phase) :=
  parses_concatBytes fun _ hs => parses_mem_tag113PickBlocks (List.mem_of_mem_drop hs)

theorem tag113PickPhase_split (phase : Fin 12) :
    tag113PickPhase = tag113PickPrefix phase ++ tag113PickSuffix phase := by
  rw [tag113PickPhase_eq_concat, tag113PickPrefix, tag113PickSuffix, ← concatBytes_append,
    List.take_append_drop]

theorem tag113PickPrefix_zero : tag113PickPrefix ⟨0, by omega⟩ = ByteArray.empty := rfl

theorem tag113PickPrefix_succ (k : Fin 11) :
    tag113PickPrefix k.succ = tag113PickPrefix k.castSucc ++ tag113PickBlock k := by
  unfold tag113PickPrefix tag113PickBlock
  simp only [Fin.val_succ, Fin.val_castSucc]
  have htake : tag113PickBlocks.take (k.val + 1) =
      tag113PickBlocks.take k.val ++ [tag113PickBlocks[k.val]'(by simp [tag113PickBlocks])] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [tag113PickBlocks]),
      Option.toList_some]
  rw [htake, concatBytes_append, concatBytes_cons, concatBytes_nil, ByteArray.append_empty]

theorem tag113PickSuffix_last : tag113PickSuffix ⟨11, by omega⟩ = ByteArray.empty := rfl

theorem tag113PickSuffix_castSucc (k : Fin 11) :
    tag113PickSuffix k.castSucc = tag113PickBlock k ++ tag113PickSuffix k.succ := by
  unfold tag113PickSuffix tag113PickBlock
  simp only [Fin.val_succ, Fin.val_castSucc]
  have hdrop : tag113PickBlocks.drop k.val =
      tag113PickBlocks[k.val]'(by simp [tag113PickBlocks]) ::
        tag113PickBlocks.drop (k.val + 1) :=
    List.drop_eq_getElem_cons (by simp [tag113PickBlocks])
  rw [hdrop, concatBytes_cons]

/-- Counted operations in block `k : Fin 11`. -/
def tag113BlockOps : Fin 11 → ℕ := ![10, 4, 4, 9, 4, 9, 4, 4, 4, 4, 5]

private theorem tag113PickBlock_len (k : Fin 11) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tag113PickBlock k) (mkSt S n pc pb) st') :
    ∃ S', st' = mkSt S' (n + tag113BlockOps k) (pc + (tag113PickBlock k).size) pb ∧
      S'.length + 2 = S.length := by
  fin_cases k
  · obtain ⟨x7, x1, x0, _, _, _, d, X, tag, hx7, hx1, hx0, -, -, -, -, hX, htag, -, rfl⟩ :=
      pin1_inv hrun
    have e1 := length_eraseIdx_of_getElem? hx7
    have e2 := length_eraseIdx_of_getElem? hx1
    have e3 := length_eraseIdx_of_getElem? hx0
    have e4 := length_eraseIdx_of_getElem? hX
    have e5 := length_eraseIdx_of_getElem? htag
    exact ⟨_, rfl, by simp only [List.length_cons] at e4; omega⟩
  · obtain ⟨y, R, d, X, H, rfl, -, hX, -, -, rfl⟩ := lookup_inv (by omega) (by omega) hrun
    have e1 := length_eraseIdx_of_getElem? hX
    exact ⟨_, rfl, by simp only [List.length_cons]; omega⟩
  · obtain ⟨y, R, d, X, H, rfl, -, hX, -, -, rfl⟩ := lookup_inv (by omega) (by omega) hrun
    have e1 := length_eraseIdx_of_getElem? hX
    exact ⟨_, rfl, by simp only [List.length_cons]; omega⟩
  · obtain ⟨xHi, xLo, _, _, d, X, tag, hxHi, hxLo, -, -, -, hX, htag, -, rfl⟩ :=
      pin23_inv (by omega) (by omega) (by omega) (by omega) (by omega) hrun
    have e1 := length_eraseIdx_of_getElem? hxHi
    have e2 := length_eraseIdx_of_getElem? hxLo
    have e3 := length_eraseIdx_of_getElem? hX
    have e4 := length_eraseIdx_of_getElem? htag
    exact ⟨_, rfl, by simp only [List.length_cons] at e3; omega⟩
  · obtain ⟨y, R, d, X, H, rfl, -, hX, -, -, rfl⟩ := lookup_inv (by omega) (by omega) hrun
    have e1 := length_eraseIdx_of_getElem? hX
    exact ⟨_, rfl, by simp only [List.length_cons]; omega⟩
  · obtain ⟨xHi, xLo, _, _, d, X, tag, hxHi, hxLo, -, -, -, hX, htag, -, rfl⟩ :=
      pin23_inv (by omega) (by omega) (by omega) (by omega) (by omega) hrun
    have e1 := length_eraseIdx_of_getElem? hxHi
    have e2 := length_eraseIdx_of_getElem? hxLo
    have e3 := length_eraseIdx_of_getElem? hX
    have e4 := length_eraseIdx_of_getElem? htag
    exact ⟨_, rfl, by simp only [List.length_cons] at e3; omega⟩
  · obtain ⟨y, R, d, X, H, rfl, -, hX, -, -, rfl⟩ := lookup_inv (by omega) (by omega) hrun
    have e1 := length_eraseIdx_of_getElem? hX
    exact ⟨_, rfl, by simp only [List.length_cons]; omega⟩
  · obtain ⟨y, R, d, X, H, rfl, -, hX, -, -, rfl⟩ := lookup_inv (by omega) (by omega) hrun
    have e1 := length_eraseIdx_of_getElem? hX
    exact ⟨_, rfl, by simp only [List.length_cons]; omega⟩
  · obtain ⟨y, R, d, X, H, rfl, -, hX, -, -, rfl⟩ := lookup_inv (by omega) (by omega) hrun
    have e1 := length_eraseIdx_of_getElem? hX
    exact ⟨_, rfl, by simp only [List.length_cons]; omega⟩
  · obtain ⟨y, R, d, X, H, rfl, -, hX, -, -, rfl⟩ := lookup_inv (by omega) (by omega) hrun
    have e1 := length_eraseIdx_of_getElem? hX
    exact ⟨_, rfl, by simp only [List.length_cons]; omega⟩
  · obtain ⟨y, d, X, H, hy, -, hX, -, -, rfl⟩ := freeLookup_inv hrun
    have e1 := length_eraseIdx_of_getElem? hy
    have e2 := length_eraseIdx_of_getElem? hX
    exact ⟨_, rfl, by omega⟩

/-- Cumulative counted ops after `k` blocks of `tag113PickPhase`. -/
def tag113CumOps : ℕ → ℕ
  | 0 => 0
  | 1 => 10
  | 2 => 14
  | 3 => 18
  | 4 => 27
  | 5 => 31
  | 6 => 40
  | 7 => 44
  | 8 => 48
  | 9 => 52
  | 10 => 56
  | _ => 61

theorem tag113_pick_len : Tag113PickLen := by
  intro ops ver script S n pc pb st' hrun
  have hpc := hrun.pc
  rw [tag113PickPhase_eq_concat] at hrun
  have hpar : ∀ s ∈ tag113PickBlocks, Parses s := fun _ hs => parses_mem_tag113PickBlocks hs
  have key := runs_concat_inv (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => ∃ S' pc', st = mkSt S' (n + tag113CumOps k) pc' pb ∧
      S'.length + 2 * k = S.length)
    (by
      intro k hk st1 st2 ⟨S1, pc1, hst1, hlen⟩ hr
      subst hst1
      have hk' : k < 11 := by simpa [tag113PickBlocks] using hk
      obtain ⟨S2, rfl, hlen2⟩ := tag113PickBlock_len ⟨k, hk'⟩ hr
      have hops : tag113CumOps k + tag113BlockOps ⟨k, hk'⟩ = tag113CumOps (k + 1) := by
        interval_cases k <;> rfl
      exact ⟨S2, _, mkSt_congr (by omega) rfl, by omega⟩)
    (mkSt S n pc pb) st' ⟨S, pc, rfl, by simp⟩ hrun
  simp only [show tag113PickBlocks.length = 11 by rfl] at key
  obtain ⟨S', pc', rfl, hlen⟩ := key
  exact ⟨S', mkSt_congr rfl hpc, hlen⟩

/-- Any accepting run of `tag113Script` leaving a single stack item forces `w.length = 44`. -/
theorem tag113_run_witness_len {coms : Fin 113 → ByteArray} {pub : ByteArray} {limits : Fin 8 → ℕ}
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) {w : List ByteArray} {n pc pb : ℕ}
    {st : ExecState} {top : ByteArray}
    (hrun : Runs ops ver script (tag113Script coms pub limits) (mkSt w n pc pb) st)
    (hstk : st.stack = [top]) :
    w.length = 44 := by
  rw [tag113_run_phases hcoms hpub hlim] at hrun
  obtain ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩ := hrun
  rw [segwitPushComs_eq] at hA
  have hA' := runs_pushes_inv (by
    intro b hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    rw [hcoms]; decide) hA
  subst hA'
  obtain ⟨S2, rfl, hlen2⟩ := tag113_pick_len ops ver script _ _ _ _ _ hB
  obtain ⟨hrem, rfl⟩ := dropPool_inv hC
  obtain ⟨S4, n4, pc4, pb4, rfl, hlen4⟩ := gates_len hlim hD
  obtain ⟨sig, R, ok, rfl, -, rfl⟩ := ordTail_inv hpub hE
  simp only [List.length_append, List.length_reverse, List.length_map, List.length_finRange,
    List.length_drop, List.length_cons] at hlen2 hlen4
  have hR : R = [] := (List.cons.inj hstk).2
  subst hR
  simp only [List.length_nil] at hlen4
  omega

/-! ### Section 4: Ghost provenance, boundary invariant, erasure, and `missed_original_cannot_finish` -/

/-- Number of variable `OP_ROLL`s completed by pick-phase boundary `phase : Fin 12`. -/
def variableRollsDone (phase : Fin 12) : ℕ := phase.val

/-- Scheduled number of numeric items above the pool at pick-phase boundary `phase : Fin 12`. -/
def tag113PrefixLen (phase : Fin 12) : ℕ :=
  ![0, 3, 2, 1, 3, 2, 4, 3, 2, 1, 0, 0] phase

/-- Ghost provenance state at a pick-phase boundary.
Tracks the surviving original commitments as `pool : List (Fin 113)` (indices into the initial
113-entry pool) so that no adversarial 20-byte tail item can masquerade as an original. -/
structure GhostPickState where
  prefixNums : List ByteArray
  pool       : List (Fin 113)
  tail       : List ByteArray
  n          : ℕ
  pc         : ℕ
  pb         : ℕ

/-- Erasure of ghost provenance to a concrete `ExecState`. -/
def GhostPickState.erase (coms : Fin 113 → ByteArray) (gs : GhostPickState) : ExecState :=
  mkSt (gs.prefixNums ++ gs.pool.map coms ++ gs.tail) gs.n gs.pc gs.pb

/-- Number of original pool entries removed so far. -/
def OriginalRemovals (gs : GhostPickState) : ℕ :=
  113 - gs.pool.length

/-- Boundary invariant at `phase : Fin 12`:
the `≤ 4`-byte prefix invariant is enforced only at these 12 pick-phase boundaries (not after
every intermediate opcode), and `pool` loses at most one original per variable `OP_ROLL`. -/
def GhostBoundaryInv (phase : Fin 12) (gs : GhostPickState) : Prop :=
  gs.prefixNums.length = tag113PrefixLen phase ∧
  (∀ x ∈ gs.prefixNums, x.size ≤ 4) ∧
  gs.pool.length ≤ 113 ∧
  OriginalRemovals gs ≤ variableRollsDone phase

/-- Reachability of a ghost boundary state over a concrete execution prefix of
`segwitPushComs coms ++ tag113PickPrefix phase` starting from witness `w`. -/
def ReachableTagsPickBoundary (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (coms : Fin 113 → ByteArray) (w : List ByteArray) (phase : Fin 12)
    (gs : GhostPickState) : Prop :=
  GhostBoundaryInv phase gs ∧
  Runs ops ver script (segwitPushComs coms ++ tag113PickPrefix phase) (mkSt w 0 0 0) (gs.erase coms)

/-- Erasure lemma back to `Runs`: any reachable ghost boundary state erases to a concrete run of
the prefix script on `gs.erase coms`. -/
theorem ReachableTagsPickBoundary.erase_runs
    {coms : Fin 113 → ByteArray} {w : List ByteArray} {phase : Fin 12} {gs : GhostPickState}
    (h : ReachableTagsPickBoundary ops ver script coms w phase gs) :
    Runs ops ver script (segwitPushComs coms ++ tag113PickPrefix phase) (mkSt w 0 0 0)
      (gs.erase coms) :=
  h.2

/-- Continuation predicate: whether `gs` at boundary `phase` can finish the remaining pick-phase
blocks, the 51 `OP_2DROP`s, the 8 ECDSA gates, and the final ordinary `OP_CHECKSIG`. -/
def CanFinishTags80 (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (coms : Fin 113 → ByteArray) (pub : ByteArray) (limits : Fin 8 → ℕ)
    (phase : Fin 12) (gs : GhostPickState) : Prop :=
  ∃ st2 st3 st4 st5,
    Runs ops ver script (tag113PickSuffix phase) (gs.erase coms) st2 ∧
    Runs ops ver script (segwitDropPool 102) st2 st3 ∧
    Runs ops ver script (segwitGatesFrom limits 0) st3 st4 ∧
    Runs ops ver script (segwitOrdTail pub) st4 st5

private theorem ghost_fixed_roll {coms : Fin 113 → ByteArray} {U T : List ByteArray}
    {pool : List (Fin 113)} {d : ℕ} {x : ByteArray}
    (hpool : pool.length ≤ 113) (hd : U.length + 113 ≤ d)
    (hget : (U ++ pool.map coms ++ T)[d]? = some x) :
    T[d - (U.length + pool.length)]? = some x ∧
    (U ++ pool.map coms ++ T).eraseIdx d =
      U ++ pool.map coms ++ T.eraseIdx (d - (U.length + pool.length)) := by
  have hge : U.length + (pool.map coms).length ≤ d := by simp; omega
  have h1 := getElem?_app3_right (U := U) (M := pool.map coms) (T := T) hge
  have h2 := eraseIdx_app3_right (U := U) (M := pool.map coms) (T := T) hge
  simp only [List.length_map] at h1 h2
  rw [h1] at hget
  exact ⟨hget, h2⟩

private theorem ghost_fixed_erase {coms : Fin 113 → ByteArray} {U T : List ByteArray}
    {pool : List (Fin 113)} {d : ℕ}
    (hpool : pool.length ≤ 113) (hd : U.length + 113 ≤ d) :
    (U ++ pool.map coms ++ T).eraseIdx d =
      U ++ pool.map coms ++ T.eraseIdx (d - (U.length + pool.length)) := by
  have hge : U.length + (pool.map coms).length ≤ d := by simp; omega
  have h2 := eraseIdx_app3_right (U := U) (M := pool.map coms) (T := T) hge
  simp only [List.length_map] at h2
  exact h2

/-- Variable `OP_ROLL` followed by a 20-byte digest `OP_EQUALVERIFY`:
* cannot pick an index `d < U.length` (every item in `U` has size `≤ 4 ≠ 20`);
* if `U.length ≤ d < U.length + pool.length`, removes one original from `pool`;
* if `U.length + pool.length ≤ d`, misses the pool and removes from `T`, leaving `pool` intact. -/
private theorem ghost_var_roll_digest {coms : Fin 113 → ByteArray} {U T : List ByteArray}
    {pool : List (Fin 113)} {d : ℕ} {X : ByteArray}
    (hU : ∀ u ∈ U, u.size ≤ 4)
    (hX : (U ++ pool.map coms ++ T)[d]? = some X)
    (hXsz : X.size = 20) :
    U.length ≤ d ∧
    ((∃ k : ℕ, ∃ hk : k < pool.length, d = U.length + k ∧ X = coms pool[k] ∧
        (U ++ pool.map coms ++ T).eraseIdx d = U ++ (pool.eraseIdx k).map coms ++ T) ∨
     (U.length + pool.length ≤ d ∧
        T[d - (U.length + pool.length)]? = some X ∧
        (U ++ pool.map coms ++ T).eraseIdx d =
          U ++ pool.map coms ++ T.eraseIdx (d - (U.length + pool.length)))) := by
  have hlo : U.length ≤ d := by
    by_contra hlt
    have hlt' : d < U.length := by omega
    rw [List.append_assoc, List.getElem?_append_left hlt', List.getElem?_eq_getElem hlt'] at hX
    have hXeq : U[d] = X := Option.some.inj hX
    have hle4 := hU U[d] (List.getElem_mem hlt')
    rw [hXeq] at hle4
    omega
  refine ⟨hlo, ?_⟩
  by_cases hhi : d < U.length + pool.length
  · left
    have hk : d - U.length < pool.length := by omega
    have hhi' : d < U.length + (pool.map coms).length := by simp; omega
    have hget := getElem?_app3_mid (U := U) (M := pool.map coms) (T := T) hlo hhi'
    rw [hget, List.getElem?_map, List.getElem?_eq_getElem hk] at hX
    have hXeq : coms pool[d - U.length] = X := Option.some.inj hX
    have her := eraseIdx_app3_mid (U := U) (M := pool.map coms) (T := T) hlo hhi'
    rw [List.eraseIdx_map] at her
    exact ⟨d - U.length, hk, by omega, hXeq.symm, her⟩
  · right
    have hge : U.length + (pool.map coms).length ≤ d := by simp; omega
    have hget := getElem?_app3_right (U := U) (M := pool.map coms) (T := T) hge
    have her := eraseIdx_app3_right (U := U) (M := pool.map coms) (T := T) hge
    simp only [List.length_map] at hget her
    rw [hget] at hX
    exact ⟨by omega, hX, her⟩

private theorem ghostStep_pin1 {coms : Fin 113 → ByteArray} {gs : GhostPickState} {st' : ExecState}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (hUlen : gs.prefixNums.length = 0) (hpool : gs.pool.length ≤ 113)
    (hrun : Runs ops ver script tag113Pin1 (gs.erase coms) st') :
    ∃ gs' : GhostPickState, st' = gs'.erase coms ∧
      gs'.prefixNums.length = 3 ∧ (∀ x ∈ gs'.prefixNums, x.size ≤ 4) ∧
      gs'.pool.length ≤ gs.pool.length ∧ gs.pool.length ≤ gs'.pool.length + 1 := by
  have hUnil : gs.prefixNums = [] := List.eq_nil_of_length_eq_zero hUlen
  unfold GhostPickState.erase at hrun
  rw [hUnil] at hrun
  obtain ⟨x7, x1, x0, a0, a1, a6, d, X, tag, hx7, hx1, hx0, ha0, ha1, ha6, -, hX, htag, hR, rfl⟩ :=
    pin1_inv hrun
  have h1 := ghost_fixed_roll (U := []) (pool := gs.pool) (T := gs.tail) hpool (by simp) hx7
  rw [h1.2] at hx1 hx0 hX htag ⊢
  have h2 := ghost_fixed_roll (U := []) (pool := gs.pool) (d := 118) hpool (by simp) hx1
  rw [h2.2] at hx0 hX htag ⊢
  have h3 := ghost_fixed_roll (U := []) (pool := gs.pool) (d := 113) hpool (by simp) hx0
  rw [h3.2] at hX htag ⊢
  set T3 := ((gs.tail.eraseIdx (143 - (([] : List ByteArray).length + gs.pool.length))).eraseIdx
      (118 - (([] : List ByteArray).length + gs.pool.length))).eraseIdx
      (113 - (([] : List ByteArray).length + gs.pool.length))
  have hU3 : ∀ u ∈ ([x0, x1, x7] : List ByteArray), u.size ≤ 4 := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact decodeNum_size_le_four ha0
    · exact decodeNum_size_le_four ha1
    · exact decodeNum_size_le_four ha6
  have hS3eq : x0 :: x1 :: x7 :: ([] ++ gs.pool.map coms ++ T3) =
      [x0, x1, x7] ++ gs.pool.map coms ++ T3 := rfl
  rw [hS3eq] at hX htag ⊢
  have hXsz : X.size = 20 := by rw [← hR]; exact hripe tag
  obtain ⟨-, hvar⟩ := ghost_var_roll_digest hU3 hX hXsz
  rcases hvar with ⟨k, hk, -, -, her⟩ | ⟨-, -, her⟩
  · rw [her]
    have hpool' : (gs.pool.eraseIdx k).length ≤ 113 := by
      simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
    have herT := ghost_fixed_erase (coms := coms) (U := [x0, x1, x7]) (pool := gs.pool.eraseIdx k) (T := T3)
      (d := 154) hpool' (by simp)
    rw [herT]
    refine ⟨⟨[x0, x1, x7], gs.pool.eraseIdx k, _, gs.n + 10, gs.pc + tag113Pin1.size, gs.pb⟩,
      rfl, rfl, hU3, ?_, ?_⟩
    · simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
    · simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
  · rw [her]
    have herT := ghost_fixed_erase (coms := coms) (U := [x0, x1, x7]) (pool := gs.pool)
      (T := T3.eraseIdx (d - ([x0, x1, x7].length + gs.pool.length))) (d := 154) hpool (by simp)
    rw [herT]
    exact ⟨⟨[x0, x1, x7], gs.pool, _, gs.n + 10, gs.pc + tag113Pin1.size, gs.pb⟩,
      rfl, rfl, hU3, le_rfl, Nat.le_succ _⟩

private theorem ghostStep_pin23 {d1 d2 dTag : ℕ} (hd1 : d1 < 2 ^ 31) (hd2 : 1 ≤ d2)
    (hd2' : d2 < 2 ^ 31) (hdT : 1 ≤ dTag) (hdT' : dTag < 2 ^ 31)
    {coms : Fin 113 → ByteArray} {gs : GhostPickState} {st' : ExecState}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (hU : ∀ x ∈ gs.prefixNums, x.size ≤ 4) (hpool : gs.pool.length ≤ 113)
    (hm1 : gs.prefixNums.length + 113 ≤ d1)
    (hm2 : gs.prefixNums.length + 114 ≤ d2)
    (hmT : gs.prefixNums.length + 116 ≤ dTag)
    (hrun : Runs ops ver script (tag113Pin23 d1 d2 dTag) (gs.erase coms) st') :
    ∃ gs' : GhostPickState, st' = gs'.erase coms ∧
      gs'.prefixNums.length = gs.prefixNums.length + 2 ∧
      (∀ x ∈ gs'.prefixNums, x.size ≤ 4) ∧
      gs'.pool.length ≤ gs.pool.length ∧ gs.pool.length ≤ gs'.pool.length + 1 := by
  unfold GhostPickState.erase at hrun
  obtain ⟨xHi, xLo, aLo, aHi, d, X, tag, hxHi, hxLo, haLo, haHi, -, hX, htag, hR, rfl⟩ :=
    pin23_inv hd1 hd2 hd2' hdT hdT' hrun
  have h1 := ghost_fixed_roll hpool hm1 hxHi
  rw [h1.2] at hxLo hX htag ⊢
  have h2 := ghost_fixed_roll hpool (d := d2 - 1) (by omega) hxLo
  rw [h2.2] at hX htag ⊢
  set T2 := (gs.tail.eraseIdx (d1 - (gs.prefixNums.length + gs.pool.length))).eraseIdx
    (d2 - 1 - (gs.prefixNums.length + gs.pool.length))
  have hU2 : ∀ u ∈ (xLo :: xHi :: gs.prefixNums), u.size ≤ 4 := by
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · exact decodeNum_size_le_four haLo
    · exact decodeNum_size_le_four haHi
    · exact hU u hu
  have hS2eq : xLo :: xHi :: (gs.prefixNums ++ gs.pool.map coms ++ T2) =
      (xLo :: xHi :: gs.prefixNums) ++ gs.pool.map coms ++ T2 := rfl
  rw [hS2eq] at hX htag ⊢
  have hXsz : X.size = 20 := by rw [← hR]; exact hripe tag
  obtain ⟨-, hvar⟩ := ghost_var_roll_digest hU2 hX hXsz
  rcases hvar with ⟨k, hk, -, -, her⟩ | ⟨-, -, her⟩
  · rw [her]
    have hpool' : (gs.pool.eraseIdx k).length ≤ 113 := by
      simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
    have herT := ghost_fixed_erase (coms := coms) (U := xLo :: xHi :: gs.prefixNums)
      (pool := gs.pool.eraseIdx k) (T := T2) (d := dTag - 1) hpool'
      (by simp only [List.length_cons]; omega)
    rw [herT]
    refine ⟨⟨xLo :: xHi :: gs.prefixNums, gs.pool.eraseIdx k, _,
        gs.n + 9, gs.pc + (tag113Pin23 d1 d2 dTag).size, gs.pb⟩,
      rfl, by simp, hU2, ?_, ?_⟩
    · simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
    · simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
  · rw [her]
    have herT := ghost_fixed_erase (coms := coms) (U := xLo :: xHi :: gs.prefixNums)
      (pool := gs.pool)
      (T := T2.eraseIdx (d - ((xLo :: xHi :: gs.prefixNums).length + gs.pool.length)))
      (d := dTag - 1) hpool (by simp only [List.length_cons]; omega)
    rw [herT]
    exact ⟨⟨xLo :: xHi :: gs.prefixNums, gs.pool, _,
        gs.n + 9, gs.pc + (tag113Pin23 d1 d2 dTag).size, gs.pb⟩,
      rfl, by simp, hU2, le_rfl, Nat.le_succ _⟩

/-- Ghost step for `tag113Lookup dPick`. Requires NO margin condition on `dPick` because
`<dPick> OP_PICK` copies without mutating the pool (handling `<115> OP_PICK` with margin `-1`). -/
private theorem ghostStep_lookup {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {coms : Fin 113 → ByteArray} {gs : GhostPickState} {st' : ExecState}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (hUpos : 0 < gs.prefixNums.length)
    (hU : ∀ x ∈ gs.prefixNums, x.size ≤ 4)
    (hrun : Runs ops ver script (tag113Lookup dPick) (gs.erase coms) st') :
    ∃ gs' : GhostPickState, st' = gs'.erase coms ∧
      gs'.prefixNums.length + 1 = gs.prefixNums.length ∧
      (∀ x ∈ gs'.prefixNums, x.size ≤ 4) ∧
      gs'.pool.length ≤ gs.pool.length ∧ gs.pool.length ≤ gs'.pool.length + 1 := by
  rcases hUcons : gs.prefixNums with _ | ⟨y0, U'⟩
  · simp [hUcons] at hUpos
  unfold GhostPickState.erase at hrun
  rw [hUcons] at hrun
  obtain ⟨y, R, d, X, H, hSeq, -, hX, -, hHash, rfl⟩ := lookup_inv hlo hhi hrun
  simp only [List.cons_append, List.cons.injEq] at hSeq
  obtain ⟨rfl, rfl⟩ := hSeq
  have hU' : ∀ u ∈ U', u.size ≤ 4 := fun u hu => hU u (by rw [hUcons]; exact List.mem_cons_of_mem _ hu)
  have hXsz : X.size = 20 := by rw [← hHash]; exact hripe (ops.sha256 H)
  obtain ⟨-, hvar⟩ := ghost_var_roll_digest (U := U') (pool := gs.pool) (T := gs.tail) hU' hX hXsz
  rcases hvar with ⟨k, hk, -, -, her⟩ | ⟨-, -, her⟩
  · rw [her]
    refine ⟨⟨U', gs.pool.eraseIdx k, gs.tail, gs.n + 4, gs.pc + (tag113Lookup dPick).size, gs.pb⟩,
      rfl, by simp, hU', ?_, ?_⟩
    · simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
    · simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
  · rw [her]
    exact ⟨⟨U', gs.pool, _, gs.n + 4, gs.pc + (tag113Lookup dPick).size, gs.pb⟩,
      rfl, by simp, hU', le_rfl, Nat.le_succ _⟩

private theorem ghostStep_freeLookup {coms : Fin 113 → ByteArray} {gs : GhostPickState}
    {st' : ExecState}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (hUlen : gs.prefixNums.length = 0) (hpool : gs.pool.length ≤ 113)
    (hrun : Runs ops ver script tag113FreeLookup (gs.erase coms) st') :
    ∃ gs' : GhostPickState, st' = gs'.erase coms ∧
      gs'.prefixNums.length = 0 ∧ (∀ x ∈ gs'.prefixNums, x.size ≤ 4) ∧
      gs'.pool.length ≤ gs.pool.length ∧ gs.pool.length ≤ gs'.pool.length + 1 := by
  have hUnil : gs.prefixNums = [] := List.eq_nil_of_length_eq_zero hUlen
  unfold GhostPickState.erase at hrun
  rw [hUnil] at hrun
  obtain ⟨y, d, X, H, hy, -, hX, -, hHash, rfl⟩ := freeLookup_inv hrun
  have h1 := ghost_fixed_roll (U := []) (pool := gs.pool) (T := gs.tail) (d := 131) hpool (by simp) hy
  rw [h1.2] at hX ⊢
  have hXsz : X.size = 20 := by rw [← hHash]; exact hripe (ops.sha256 H)
  obtain ⟨-, hvar⟩ := ghost_var_roll_digest (U := []) (pool := gs.pool) (by simp) hX hXsz
  rcases hvar with ⟨k, hk, -, -, her⟩ | ⟨-, -, her⟩
  · rw [her]
    refine ⟨⟨[], gs.pool.eraseIdx k, _, gs.n + 5, gs.pc + tag113FreeLookup.size, gs.pb⟩,
      rfl, rfl, by simp, ?_, ?_⟩
    · simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
    · simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
  · rw [her]
    exact ⟨⟨[], gs.pool, _, gs.n + 5, gs.pc + tag113FreeLookup.size, gs.pb⟩,
      rfl, rfl, by simp, le_rfl, Nat.le_succ _⟩

/-- One ghost-provenance transition across block `k : Fin 11` of `tag113PickPhase`. -/
theorem ghostPickBlock_step {coms : Fin 113 → ByteArray} (k : Fin 11) {gs : GhostPickState}
    {st' : ExecState}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (hinv : GhostBoundaryInv k.castSucc gs)
    (hrun : Runs ops ver script (tag113PickBlock k) (gs.erase coms) st') :
    ∃ gs' : GhostPickState, st' = gs'.erase coms ∧
      GhostBoundaryInv k.succ gs' ∧
      gs'.pool.length ≤ gs.pool.length ∧
      gs.pool.length ≤ gs'.pool.length + 1 := by
  obtain ⟨hUlen, hU, hpool, hrem⟩ := hinv
  unfold OriginalRemovals variableRollsDone at hrem
  simp only [Fin.val_castSucc] at hrem
  have hrem_step : ∀ {gs' : GhostPickState},
      gs.pool.length ≤ gs'.pool.length + 1 → OriginalRemovals gs' ≤ variableRollsDone k.succ := by
    intro gs' hle
    unfold OriginalRemovals variableRollsDone
    simp only [Fin.val_succ]
    omega
  fin_cases k
  · obtain ⟨gs', h1, h2, h3, h4, h5⟩ := ghostStep_pin1 hripe hUlen hpool hrun
    exact ⟨gs', h1, ⟨h2, h3, by omega, hrem_step h5⟩, h4, h5⟩
  · obtain ⟨gs', h1, h2, h3, h4, h5⟩ :=
      ghostStep_lookup (by omega) (by omega) hripe (by dsimp [tag113PrefixLen] at hUlen; omega) hU hrun
    exact ⟨gs', h1, ⟨by dsimp [tag113PrefixLen] at hUlen ⊢; omega, h3, by omega, hrem_step h5⟩, h4, h5⟩
  · obtain ⟨gs', h1, h2, h3, h4, h5⟩ :=
      ghostStep_lookup (by omega) (by omega) hripe (by dsimp [tag113PrefixLen] at hUlen; omega) hU hrun
    exact ⟨gs', h1, ⟨by dsimp [tag113PrefixLen] at hUlen ⊢; omega, h3, by omega, hrem_step h5⟩, h4, h5⟩
  · obtain ⟨gs', h1, h2, h3, h4, h5⟩ :=
      ghostStep_pin23 (by omega) (by omega) (by omega) (by omega) (by omega) hripe hU hpool
        (by simp [tag113PrefixLen] at hUlen; omega) (by simp [tag113PrefixLen] at hUlen; omega)
        (by simp [tag113PrefixLen] at hUlen; omega) hrun
    exact ⟨gs', h1, ⟨by simp [tag113PrefixLen] at hUlen ⊢; omega, h3, by omega, hrem_step h5⟩, h4, h5⟩
  · obtain ⟨gs', h1, h2, h3, h4, h5⟩ :=
      ghostStep_lookup (by omega) (by omega) hripe (by dsimp [tag113PrefixLen] at hUlen; omega) hU hrun
    exact ⟨gs', h1, ⟨by dsimp [tag113PrefixLen] at hUlen ⊢; omega, h3, by omega, hrem_step h5⟩, h4, h5⟩
  · obtain ⟨gs', h1, h2, h3, h4, h5⟩ :=
      ghostStep_pin23 (by omega) (by omega) (by omega) (by omega) (by omega) hripe hU hpool
        (by simp [tag113PrefixLen] at hUlen; omega) (by simp [tag113PrefixLen] at hUlen; omega)
        (by simp [tag113PrefixLen] at hUlen; omega) hrun
    exact ⟨gs', h1, ⟨by simp [tag113PrefixLen] at hUlen ⊢; omega, h3, by omega, hrem_step h5⟩, h4, h5⟩
  · obtain ⟨gs', h1, h2, h3, h4, h5⟩ :=
      ghostStep_lookup (by omega) (by omega) hripe (by dsimp [tag113PrefixLen] at hUlen; omega) hU hrun
    exact ⟨gs', h1, ⟨by dsimp [tag113PrefixLen] at hUlen ⊢; omega, h3, by omega, hrem_step h5⟩, h4, h5⟩
  · obtain ⟨gs', h1, h2, h3, h4, h5⟩ :=
      ghostStep_lookup (by omega) (by omega) hripe (by dsimp [tag113PrefixLen] at hUlen; omega) hU hrun
    exact ⟨gs', h1, ⟨by dsimp [tag113PrefixLen] at hUlen ⊢; omega, h3, by omega, hrem_step h5⟩, h4, h5⟩
  · obtain ⟨gs', h1, h2, h3, h4, h5⟩ :=
      ghostStep_lookup (by omega) (by omega) hripe (by dsimp [tag113PrefixLen] at hUlen; omega) hU hrun
    exact ⟨gs', h1, ⟨by dsimp [tag113PrefixLen] at hUlen ⊢; omega, h3, by omega, hrem_step h5⟩, h4, h5⟩
  · obtain ⟨gs', h1, h2, h3, h4, h5⟩ :=
      ghostStep_lookup (by omega) (by omega) hripe (by dsimp [tag113PrefixLen] at hUlen; omega) hU hrun
    exact ⟨gs', h1, ⟨by dsimp [tag113PrefixLen] at hUlen ⊢; omega, h3, by omega, hrem_step h5⟩, h4, h5⟩
  · obtain ⟨gs', h1, h2, h3, h4, h5⟩ := ghostStep_freeLookup hripe hUlen hpool hrun
    exact ⟨gs', h1, ⟨h2, h3, by omega, hrem_step h5⟩, h4, h5⟩

/-- Running the remaining `11 - phase.val` pick blocks from a valid ghost boundary state `gs`
produces a terminal boundary-11 ghost state `gs11` losing at most `11 - phase.val` additional
original commitments. -/
theorem ghostPickSuffix_pool_bound {coms : Fin 113 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (phase : Fin 12) {gs : GhostPickState} {st2 : ExecState}
    (hinv : GhostBoundaryInv phase gs)
    (hrun : Runs ops ver script (tag113PickSuffix phase) (gs.erase coms) st2) :
    ∃ gs11 : GhostPickState, st2 = gs11.erase coms ∧
      GhostBoundaryInv ⟨11, by omega⟩ gs11 ∧
      gs.pool.length ≤ gs11.pool.length + (11 - phase.val) := by
  suffices ∀ (rem : ℕ) (p : Fin 12), 11 - p.val = rem →
      ∀ (gs : GhostPickState), GhostBoundaryInv p gs →
        Runs ops ver script (tag113PickSuffix p) (gs.erase coms) st2 →
        ∃ gs11 : GhostPickState, st2 = gs11.erase coms ∧
          GhostBoundaryInv ⟨11, by omega⟩ gs11 ∧
          gs.pool.length ≤ gs11.pool.length + rem from
    this (11 - phase.val) phase rfl gs hinv hrun
  intro rem
  induction rem with
  | zero =>
    intro p hp gs hinv hrun
    have hp11 : p = ⟨11, by decide⟩ := Fin.ext (by show p.val = 11; have := p.isLt; omega)
    subst hp11
    rw [tag113PickSuffix_last, runs_empty_iff] at hrun
    exact ⟨gs, hrun, hinv, by omega⟩
  | succ rem ih =>
    intro p hp gs hinv hrun
    have hplt : p.val < 11 := by omega
    let k : Fin 11 := ⟨p.val, hplt⟩
    have hpk : p = k.castSucc := Fin.ext rfl
    rw [hpk] at hinv hrun
    rw [tag113PickSuffix_castSucc k,
      Runs.append_iff (parses_tag113PickBlock k) (parses_tag113PickSuffix k.succ)] at hrun
    obtain ⟨stMid, hblk, hsuf⟩ := hrun
    obtain ⟨gsMid, rfl, hinvMid, -, hpoolMid⟩ := ghostPickBlock_step k hripe hinv hblk
    obtain ⟨gs11, hst2, hinv11, hpool11⟩ :=
      ih k.succ (by simp [k]; omega) gsMid hinvMid hsuf
    exact ⟨gs11, hst2, hinv11, by omega⟩

/-- **Continuation impossibility after any missed original.**
If at any pick-phase boundary `phase` fewer than `variableRollsDone phase` original commitments
have left the 113-entry pool, then the remaining pick blocks can remove at most `11 - phase.val`
more originals, leaving at least `103` originals at cleanup (`u = 0`). Dropping `102` items places
a 20-byte original commitment at depth `0` entering `segwitGatesFrom limits 0`, which
`Segwit.gates_bad` excludes. -/
theorem missed_original_cannot_finish
    {coms : Fin 113 → ByteArray} {pub : ByteArray} {limits : Fin 8 → ℕ}
    {w : List ByteArray} {phase : Fin 12} {gs : GhostPickState}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (hcoms : ∀ j, (coms j).size = 20)
    (hlim : ∀ i, limits i ≤ MAX_PUSH)
    (hp : ReachableTagsPickBoundary ops ver script coms w phase gs)
    (hm : OriginalRemovals gs < variableRollsDone phase) :
    ¬ CanFinishTags80 ops ver script coms pub limits phase gs := by
  rintro ⟨st2, st3, st4, st5, hSuf, hC, hD, -⟩
  obtain ⟨gs11, rfl, hinv11, hpoolBound⟩ :=
    ghostPickSuffix_pool_bound hripe phase hp.1 hSuf
  have hge103 : 103 ≤ gs11.pool.length := by
    have hle113 := hp.1.2.2.1
    unfold OriginalRemovals variableRollsDone at hm
    omega
  have hU11 : gs11.prefixNums = [] := List.eq_nil_of_length_eq_zero hinv11.1
  unfold GhostPickState.erase at hC
  rw [hU11, List.nil_append] at hC
  obtain ⟨-, rfl⟩ := dropPool_inv hC
  have h102 : 102 < (gs11.pool.map coms).length := by simp; omega
  have hget : ((gs11.pool.map coms ++ gs11.tail).drop 102)[0]? =
      some (coms (gs11.pool[102]'(by omega))) := by
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_append_left h102,
      List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    rfl
  exact gates_bad hlim (by decide : 0 < 8) hget (hcoms _) hD

/-- Any concrete execution prefix of `segwitPushComs coms ++ tag113PickPrefix phase` lifts to a
reachable ghost boundary state `gs` whose erasure is the concrete end state `st`. -/
theorem ghostPickPrefix_reachable {coms : Fin 113 → ByteArray} {w : List ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (hcoms : ∀ j, (coms j).size = 20)
    (phase : Fin 12) {st : ExecState}
    (hrun : Runs ops ver script (segwitPushComs coms ++ tag113PickPrefix phase) (mkSt w 0 0 0) st) :
    ∃ gs : GhostPickState, st = gs.erase coms ∧
      ReachableTagsPickBoundary ops ver script coms w phase gs := by
  suffices ∀ (k : ℕ) (hk : k < 12) {st : ExecState},
      Runs ops ver script (segwitPushComs coms ++ tag113PickPrefix ⟨k, hk⟩) (mkSt w 0 0 0) st →
      ∃ gs : GhostPickState, st = gs.erase coms ∧
        ReachableTagsPickBoundary ops ver script coms w ⟨k, hk⟩ gs from
    this phase.val phase.isLt hrun
  intro k
  induction k with
  | zero =>
    intro hk st hrun
    rw [tag113PickPrefix_zero, ByteArray.append_empty] at hrun
    have hA := hrun
    rw [segwitPushComs_eq] at hA
    have hA' := runs_pushes_inv (by
      intro b hb
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
      rw [hcoms]; decide) hA
    have hrev : (List.map coms (List.finRange 113).reverse).reverse =
        (List.finRange 113).map coms := by
      rw [← List.map_reverse, List.reverse_reverse]
    rw [hrev] at hA'
    let gs0 : GhostPickState :=
      ⟨[], List.finRange 113, w, 0, (segwitPushComs coms).size, 0⟩
    have hst : st = gs0.erase coms := by
      simpa [gs0, GhostPickState.erase, segwitPushComs_eq] using hA'
    refine ⟨gs0, hst, ⟨rfl, by simp [gs0], by simp [gs0], by simp [OriginalRemovals, gs0]⟩, ?_⟩
    rw [tag113PickPrefix_zero, ByteArray.append_empty, ← hst]
    exact hrun
  | succ k ih =>
    intro hk st hrun
    let kf : Fin 11 := ⟨k, by omega⟩
    have hsplit : segwitPushComs coms ++ tag113PickPrefix ⟨k + 1, hk⟩ =
        (segwitPushComs coms ++ tag113PickPrefix kf.castSucc) ++ tag113PickBlock kf := by
      rw [show (⟨k + 1, hk⟩ : Fin 12) = kf.succ from rfl, tag113PickPrefix_succ kf,
        ByteArray.append_assoc]
    rw [hsplit, Runs.append_iff ((parses_pushComs hcoms).append (parses_tag113PickPrefix kf.castSucc))
      (parses_tag113PickBlock kf)] at hrun
    obtain ⟨stPrev, hPrev, hBlk⟩ := hrun
    obtain ⟨gsPrev, rfl, hReachPrev⟩ := ih (by omega) hPrev
    obtain ⟨gsNext, rfl, hInvNext, -, -⟩ := ghostPickBlock_step kf hripe hReachPrev.1 hBlk
    refine ⟨gsNext, rfl, hInvNext, ?_⟩
    rw [hsplit, Runs.append_iff ((parses_pushComs hcoms).append (parses_tag113PickPrefix kf.castSucc))
      (parses_tag113PickBlock kf)]
    exact ⟨gsPrev.erase coms, hPrev, hBlk⟩

/-! ### Section 5: Clean-path replay and `tag113_pick_sound` -/

private theorem ghostReach_step {coms : Fin 113 → ByteArray} {w : List ByteArray}
    (hcoms : ∀ j, (coms j).size = 20) (k : Fin 11) {gs gs' : GhostPickState}
    (hreach : ReachableTagsPickBoundary ops ver script coms w k.castSucc gs)
    (hinv' : GhostBoundaryInv k.succ gs')
    (hblk : Runs ops ver script (tag113PickBlock k) (gs.erase coms) (gs'.erase coms)) :
    ReachableTagsPickBoundary ops ver script coms w k.succ gs' := by
  refine ⟨hinv', ?_⟩
  rw [tag113PickPrefix_succ k, ← ByteArray.append_assoc,
    Runs.append_iff ((parses_pushComs hcoms).append (parses_tag113PickPrefix k.castSucc))
      (parses_tag113PickBlock k)]
  exact ⟨gs.erase coms, hreach.2, hblk⟩

private theorem clean_pin1 {coms : Fin 113 → ByteArray} {pub : ByteArray} {limits : Fin 8 → ℕ}
    {w T : List ByteArray} {pool : List (Fin 113)} {n pc pb : ℕ}
    {st1 st2 st3 st4 st5 : ExecState}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (hcoms : ∀ j, (coms j).size = 20)
    (hlim : ∀ i, limits i ≤ MAX_PUSH)
    (hpool : pool.length = 113)
    (hreach : ReachableTagsPickBoundary ops ver script coms w ⟨0, by decide⟩
      ⟨[], pool, T, n, pc, pb⟩)
    (hblk : Runs ops ver script tag113Pin1
      (GhostPickState.erase coms ⟨[], pool, T, n, pc, pb⟩) st1)
    (hSuf : Runs ops ver script (tag113PickSuffix ⟨1, by decide⟩) st1 st2)
    (hC : Runs ops ver script (segwitDropPool 102) st2 st3)
    (hD : Runs ops ver script (segwitGatesFrom limits 0) st3 st4)
    (hE : Runs ops ver script (segwitOrdTail pub) st4 st5) :
    ∃ x7 x1 x0 a0 a1 a6, ∃ d idx : ℕ, ∃ hk : idx < pool.length, ∃ tag, ∃ pool' : List (Fin 113),
      T[30]? = some x7 ∧
      (T.eraseIdx 30)[5]? = some x1 ∧
      ((T.eraseIdx 30).eraseIdx 5)[0]? = some x0 ∧
      decodeNum x0 = some a0 ∧ decodeNum x1 = some a1 ∧ decodeNum x7 = some a6 ∧
      (d : ℤ) = a6 - a1 + a0 ∧ d = 3 + idx ∧
      (((T.eraseIdx 30).eraseIdx 5).eraseIdx 0)[39]? = some tag ∧
      ops.ripemd160 tag = coms pool[idx] ∧
      pool' = pool.eraseIdx idx ∧
      let gs1 : GhostPickState :=
        ⟨[x0, x1, x7], pool',
          ((((T.eraseIdx 30).eraseIdx 5).eraseIdx 0).eraseIdx 39),
          n + 10, pc + tag113Pin1.size, pb⟩
      st1 = gs1.erase coms ∧
      ReachableTagsPickBoundary ops ver script coms w ⟨1, by decide⟩ gs1 ∧
      pool'.length = 112 := by
  have hblk' := hblk
  dsimp only [GhostPickState.erase] at hblk
  obtain ⟨x7, x1, x0, a0, a1, a6, d, X, tag, hx7, hx1, hx0, ha0, ha1, ha6, hdEq, hX, htag, hR, rfl⟩ :=
    pin1_inv hblk
  have h1 := ghost_fixed_roll (U := []) (pool := pool) (T := T) (by omega) (by simp) hx7
  simp only [List.length_nil, Nat.zero_add, hpool, show 143 - 113 = 30 by decide] at h1
  rw [h1.2] at hx1 hx0 hX htag ⊢
  have h2 := ghost_fixed_roll (U := []) (pool := pool) (d := 118) (by omega) (by simp) hx1
  simp only [List.length_nil, Nat.zero_add, hpool, show 118 - 113 = 5 by decide] at h2
  rw [h2.2] at hx0 hX htag ⊢
  have h3 := ghost_fixed_roll (U := []) (pool := pool) (d := 113) (by omega) (by simp) hx0
  simp only [List.length_nil, Nat.zero_add, hpool, show 113 - 113 = 0 by decide] at h3
  rw [h3.2] at hX htag ⊢
  set T3 := ((T.eraseIdx 30).eraseIdx 5).eraseIdx 0
  have hU3 : ∀ u ∈ ([x0, x1, x7] : List ByteArray), u.size ≤ 4 := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact decodeNum_size_le_four ha0
    · exact decodeNum_size_le_four ha1
    · exact decodeNum_size_le_four ha6
  have hS3eq : x0 :: x1 :: x7 :: ([] ++ pool.map coms ++ T3) =
      [x0, x1, x7] ++ pool.map coms ++ T3 := rfl
  rw [hS3eq] at hX htag ⊢
  have hXsz : X.size = 20 := by rw [← hR]; exact hripe tag
  obtain ⟨-, hvar⟩ := ghost_var_roll_digest hU3 hX hXsz
  rcases hvar with ⟨idx, hk, hdIdx, hXeq, her⟩ | ⟨-, -, her⟩
  · rw [her] at htag ⊢
    have hpool' : (pool.eraseIdx idx).length = 112 := by
      simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
    have h4 := ghost_fixed_roll (U := [x0, x1, x7]) (pool := pool.eraseIdx idx) (T := T3)
      (d := 154) (by omega) (by simp) htag
    simp only [List.length_cons, List.length_nil, hpool',
      show 154 - (0 + 1 + 1 + 1 + 112) = 39 by decide] at h4
    rw [h4.2]
    let gs1 : GhostPickState :=
      ⟨[x0, x1, x7], pool.eraseIdx idx, T3.eraseIdx 39, n + 10, pc + tag113Pin1.size, pb⟩
    have hinv1 : GhostBoundaryInv ⟨1, by decide⟩ gs1 :=
      ⟨rfl, hU3, by dsimp [gs1]; omega, by unfold OriginalRemovals variableRollsDone; dsimp [gs1]; omega⟩
    have hst_eq : mkSt (((x0 :: x1 :: x7 :: ((([] ++ List.map coms pool ++ T).eraseIdx 143).eraseIdx 118).eraseIdx 113).eraseIdx d).eraseIdx 154)
        (n + 10) (pc + tag113Pin1.size) pb = gs1.erase coms := by
      rw [h1.2, h2.2, h3.2, hS3eq, her, h4.2]; rfl
    exact ⟨x7, x1, x0, a0, a1, a6, d, idx, hk, tag, pool.eraseIdx idx, h1.1, h2.1, h3.1, ha0, ha1, ha6, hdEq,
      by simpa using hdIdx, h4.1, by rw [hR, hXeq], rfl, rfl,
      ghostReach_step hcoms ⟨0, by decide⟩ hreach hinv1 (hst_eq ▸ hblk'), hpool'⟩
  · exfalso
    have h4 := ghost_fixed_erase (coms := coms) (U := [x0, x1, x7]) (pool := pool)
      (T := T3.eraseIdx (d - ([x0, x1, x7].length + pool.length))) (d := 154) (by omega) (by simp)
    let gsBad : GhostPickState :=
      ⟨[x0, x1, x7], pool,
        (T3.eraseIdx (d - ([x0, x1, x7].length + pool.length))).eraseIdx
          (154 - ([x0, x1, x7].length + pool.length)),
        n + 10, pc + tag113Pin1.size, pb⟩
    have hst_eq : mkSt (((x0 :: x1 :: x7 :: ((([] ++ List.map coms pool ++ T).eraseIdx 143).eraseIdx 118).eraseIdx 113).eraseIdx d).eraseIdx 154)
        (n + 10) (pc + tag113Pin1.size) pb = gsBad.erase coms := by
      rw [h1.2, h2.2, h3.2, hS3eq, her, h4]; rfl
    have hinvBad : GhostBoundaryInv ⟨1, by decide⟩ gsBad :=
      ⟨rfl, hU3, by dsimp [gsBad]; omega, by unfold OriginalRemovals variableRollsDone; dsimp [gsBad]; omega⟩
    have hreachBad := ghostReach_step hcoms ⟨0, by decide⟩ hreach hinvBad (hst_eq ▸ hblk')
    exact missed_original_cannot_finish hripe hcoms hlim hreachBad
      (by unfold OriginalRemovals variableRollsDone; dsimp [gsBad]; omega)
      ⟨st2, st3, st4, st5, hst_eq ▸ hSuf, hC, hD, hE⟩

private theorem clean_pin23 {coms : Fin 113 → ByteArray} {pub : ByteArray} {limits : Fin 8 → ℕ}
    {w U T : List ByteArray} {pool : List (Fin 113)} {n pc pb : ℕ}
    {k : Fin 11} {d1 d2 dTag : ℕ} {stNext st2 st3 st4 st5 : ExecState}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (hcoms : ∀ j, (coms j).size = 20)
    (hlim : ∀ i, limits i ≤ MAX_PUSH)
    (hblkEq : tag113PickBlock k = tag113Pin23 d1 d2 dTag)
    (hd1 : d1 < 2 ^ 31) (hd2 : 1 ≤ d2) (hd2' : d2 < 2 ^ 31)
    (hdT : 1 ≤ dTag) (hdT' : dTag < 2 ^ 31)
    (hm1 : U.length + 113 ≤ d1) (hm2 : U.length + 114 ≤ d2) (hmT : U.length + 116 ≤ dTag)
    (hUlen' : U.length + 2 = tag113PrefixLen k.succ)
    (hpool : pool.length = 113 - k.val)
    (hreach : ReachableTagsPickBoundary ops ver script coms w k.castSucc
      ⟨U, pool, T, n, pc, pb⟩)
    (hblk : Runs ops ver script (tag113PickBlock k)
      (GhostPickState.erase coms ⟨U, pool, T, n, pc, pb⟩) stNext)
    (hSuf : Runs ops ver script (tag113PickSuffix k.succ) stNext st2)
    (hC : Runs ops ver script (segwitDropPool 102) st2 st3)
    (hD : Runs ops ver script (segwitGatesFrom limits 0) st3 st4)
    (hE : Runs ops ver script (segwitOrdTail pub) st4 st5) :
    ∃ xHi xLo aLo aHi, ∃ d idx : ℕ, ∃ hk : idx < pool.length, ∃ tag, ∃ pool' : List (Fin 113),
      let off1 := d1 - (U.length + (113 - k.val))
      let off2 := d2 - 1 - (U.length + (113 - k.val))
      let offT := dTag - 1 - (U.length + 2 + (113 - (k.val + 1)))
      T[off1]? = some xHi ∧
      (T.eraseIdx off1)[off2]? = some xLo ∧
      decodeNum xLo = some aLo ∧ decodeNum xHi = some aHi ∧
      (d : ℤ) = ((aHi - aLo).natAbs : ℤ) ∧ d = U.length + 2 + idx ∧
      ((T.eraseIdx off1).eraseIdx off2)[offT]? = some tag ∧
      ops.ripemd160 tag = coms pool[idx] ∧
      pool' = pool.eraseIdx idx ∧
      let gs' : GhostPickState :=
        ⟨xLo :: xHi :: U, pool', ((T.eraseIdx off1).eraseIdx off2).eraseIdx offT,
          n + 9, pc + (tag113Pin23 d1 d2 dTag).size, pb⟩
      stNext = gs'.erase coms ∧
      ReachableTagsPickBoundary ops ver script coms w k.succ gs' ∧
      pool'.length = 113 - (k.val + 1) := by
  have hblk' := hblk
  rw [hblkEq] at hblk
  dsimp only [GhostPickState.erase] at hblk
  obtain ⟨xHi, xLo, aLo, aHi, d, X, tag, hxHi, hxLo, haLo, haHi, hdEq, hX, htag, hR, rfl⟩ :=
    pin23_inv hd1 hd2 hd2' hdT hdT' hblk
  have hU := hreach.1.2.1
  have h1 := ghost_fixed_roll (U := U) (pool := pool) (T := T) (by omega) hm1 hxHi
  rw [hpool] at h1
  rw [h1.2] at hxLo hX htag ⊢
  have h2 := ghost_fixed_roll (U := U) (pool := pool) (d := d2 - 1) (by omega) (by omega) hxLo
  rw [hpool] at h2
  rw [h2.2] at hX htag ⊢
  set T2 := (T.eraseIdx (d1 - (U.length + (113 - k.val)))).eraseIdx (d2 - 1 - (U.length + (113 - k.val)))
  have hU2 : ∀ u ∈ (xLo :: xHi :: U), u.size ≤ 4 := by
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · exact decodeNum_size_le_four haLo
    · exact decodeNum_size_le_four haHi
    · exact hU u hu
  have hS2eq : xLo :: xHi :: (U ++ pool.map coms ++ T2) = (xLo :: xHi :: U) ++ pool.map coms ++ T2 := rfl
  rw [hS2eq] at hX htag ⊢
  have hXsz : X.size = 20 := by rw [← hR]; exact hripe tag
  obtain ⟨-, hvar⟩ := ghost_var_roll_digest hU2 hX hXsz
  rcases hvar with ⟨idx, hk, hdIdx, hXeq, her⟩ | ⟨-, -, her⟩
  · rw [her] at htag ⊢
    have hpool' : (pool.eraseIdx idx).length = 113 - (k.val + 1) := by
      simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
    have h3 := ghost_fixed_roll (U := xLo :: xHi :: U) (pool := pool.eraseIdx idx) (T := T2)
      (d := dTag - 1) (by omega) (by simp only [List.length_cons]; omega) htag
    have hoffT : (xLo :: xHi :: U).length + (pool.eraseIdx idx).length =
        U.length + 2 + (113 - (k.val + 1)) := by
      simp only [List.length_cons, hpool']
    rw [hoffT] at h3
    rw [h3.2]
    let gs' : GhostPickState :=
      ⟨xLo :: xHi :: U, pool.eraseIdx idx, T2.eraseIdx (dTag - 1 - (U.length + 2 + (113 - (k.val + 1)))),
        n + 9, pc + (tag113Pin23 d1 d2 dTag).size, pb⟩
    have hinv' : GhostBoundaryInv k.succ gs' :=
      ⟨by simpa [gs'] using hUlen', hU2, by dsimp [gs']; omega,
        by unfold OriginalRemovals variableRollsDone; simp only [Fin.val_succ]; dsimp [gs']; omega⟩
    have hst_eq : mkSt (((xLo :: xHi :: ((U ++ List.map coms pool ++ T).eraseIdx d1).eraseIdx (d2 - 1)).eraseIdx d).eraseIdx (dTag - 1))
        (n + 9) (pc + (tag113Pin23 d1 d2 dTag).size) pb = gs'.erase coms := by
      rw [h1.2, h2.2, hS2eq, her, h3.2]; rfl
    exact ⟨xHi, xLo, aLo, aHi, d, idx, hk, tag, pool.eraseIdx idx, h1.1, h2.1, haLo, haHi, hdEq,
      by simp only [List.length_cons] at hdIdx; omega, h3.1, by rw [hR, hXeq], rfl, rfl,
      ghostReach_step hcoms k hreach hinv' (hst_eq ▸ hblk'), hpool'⟩
  · exfalso
    have h3 := ghost_fixed_erase (coms := coms) (U := xLo :: xHi :: U) (pool := pool)
      (T := T2.eraseIdx (d - ((xLo :: xHi :: U).length + pool.length)))
      (d := dTag - 1) (by omega) (by simp only [List.length_cons]; omega)
    let gsBad : GhostPickState :=
      ⟨xLo :: xHi :: U, pool,
        (T2.eraseIdx (d - ((xLo :: xHi :: U).length + pool.length))).eraseIdx
          (dTag - 1 - ((xLo :: xHi :: U).length + pool.length)),
        n + 9, pc + (tag113Pin23 d1 d2 dTag).size, pb⟩
    have hst_eq : mkSt (((xLo :: xHi :: ((U ++ List.map coms pool ++ T).eraseIdx d1).eraseIdx (d2 - 1)).eraseIdx d).eraseIdx (dTag - 1))
        (n + 9) (pc + (tag113Pin23 d1 d2 dTag).size) pb = gsBad.erase coms := by
      rw [h1.2, h2.2, hS2eq, her, h3]; rfl
    have hinvBad : GhostBoundaryInv k.succ gsBad :=
      ⟨by simpa [gsBad] using hUlen', hU2, by dsimp [gsBad]; omega,
        by unfold OriginalRemovals variableRollsDone; simp only [Fin.val_succ]; dsimp [gsBad]; omega⟩
    have hreachBad := ghostReach_step hcoms k hreach hinvBad (hst_eq ▸ hblk')
    exact missed_original_cannot_finish hripe hcoms hlim hreachBad
      (by unfold OriginalRemovals variableRollsDone; simp only [Fin.val_succ]; dsimp [gsBad]; omega)
      ⟨st2, st3, st4, st5, hst_eq ▸ hSuf, hC, hD, hE⟩

private theorem clean_lookup {coms : Fin 113 → ByteArray} {pub : ByteArray} {limits : Fin 8 → ℕ}
    {w U' T : List ByteArray} {y : ByteArray} {pool : List (Fin 113)} {n pc pb : ℕ}
    {k : Fin 11} {dPick : ℕ} {stNext st2 st3 st4 st5 : ExecState}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (hcoms : ∀ j, (coms j).size = 20)
    (hlim : ∀ i, limits i ≤ MAX_PUSH)
    (hblkEq : tag113PickBlock k = tag113Lookup dPick)
    (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    (hUlen' : U'.length = tag113PrefixLen k.succ)
    (hpool : pool.length = 113 - k.val)
    (hmPick : U'.length + (pool.length - 1) ≤ dPick - 1)
    (hreach : ReachableTagsPickBoundary ops ver script coms w k.castSucc
      ⟨y :: U', pool, T, n, pc, pb⟩)
    (hblk : Runs ops ver script (tag113PickBlock k)
      (GhostPickState.erase coms ⟨y :: U', pool, T, n, pc, pb⟩) stNext)
    (hSuf : Runs ops ver script (tag113PickSuffix k.succ) stNext st2)
    (hC : Runs ops ver script (segwitDropPool 102) st2 st3)
    (hD : Runs ops ver script (segwitGatesFrom limits 0) st3 st4)
    (hE : Runs ops ver script (segwitOrdTail pub) st4 st5) :
    ∃ d idx : ℕ, ∃ hk : idx < pool.length, ∃ H, ∃ pool' : List (Fin 113),
      decodeNum y = some (d : ℤ) ∧ d = U'.length + idx ∧
      T[dPick - 1 - (U'.length + (113 - (k.val + 1)))]? = some H ∧
      ops.hash160 H = coms pool[idx] ∧
      pool' = pool.eraseIdx idx ∧
      let gs' : GhostPickState :=
        ⟨U', pool', T, n + 4, pc + (tag113Lookup dPick).size, pb⟩
      stNext = gs'.erase coms ∧
      ReachableTagsPickBoundary ops ver script coms w k.succ gs' ∧
      pool'.length = 113 - (k.val + 1) := by
  have hblk' := hblk
  rw [hblkEq] at hblk
  dsimp only [GhostPickState.erase] at hblk
  obtain ⟨y0, R, d, X, H, hSeq, hd, hX, hH, hHash, rfl⟩ := lookup_inv hlo hhi hblk
  simp only [List.cons_append, List.cons.injEq] at hSeq
  obtain ⟨rfl, rfl⟩ := hSeq
  have hU' : ∀ u ∈ U', u.size ≤ 4 := fun u hu => hreach.1.2.1 u (List.mem_cons_of_mem _ hu)
  have hXsz : X.size = 20 := by rw [← hHash]; exact hripe (ops.sha256 H)
  obtain ⟨-, hvar⟩ := ghost_var_roll_digest (U := U') (pool := pool) (T := T) hU' hX hXsz
  rcases hvar with ⟨idx, hk, hdIdx, hXeq, her⟩ | ⟨-, -, her⟩
  · rw [her] at hH ⊢
    have hpool' : (pool.eraseIdx idx).length = 113 - (k.val + 1) := by
      simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
    have hge : U'.length + ((pool.eraseIdx idx).map coms).length ≤ dPick - 1 := by
      rw [List.length_map, hpool']; omega
    have hgetH := getElem?_app3_right (U := U') (M := (pool.eraseIdx idx).map coms) (T := T) hge
    rw [List.length_map, hpool'] at hgetH
    rw [hgetH] at hH
    let gs' : GhostPickState :=
      ⟨U', pool.eraseIdx idx, T, n + 4, pc + (tag113Lookup dPick).size, pb⟩
    have hinv' : GhostBoundaryInv k.succ gs' :=
      ⟨hUlen', hU', by dsimp [gs']; omega,
        by unfold OriginalRemovals variableRollsDone; simp only [Fin.val_succ]; dsimp [gs']; omega⟩
    have hst_eq : mkSt ((U' ++ List.map coms pool ++ T).eraseIdx d)
        (n + 4) (pc + (tag113Lookup dPick).size) pb = gs'.erase coms := by
      rw [her]; rfl
    exact ⟨d, idx, hk, H, pool.eraseIdx idx, hd, hdIdx, hH, by rw [hHash, hXeq], rfl, rfl,
      ghostReach_step hcoms k hreach hinv' (hst_eq ▸ hblk'), hpool'⟩
  · exfalso
    let gsBad : GhostPickState :=
      ⟨U', pool, T.eraseIdx (d - (U'.length + pool.length)),
        n + 4, pc + (tag113Lookup dPick).size, pb⟩
    have hst_eq : mkSt ((U' ++ List.map coms pool ++ T).eraseIdx d)
        (n + 4) (pc + (tag113Lookup dPick).size) pb = gsBad.erase coms := by
      rw [her]; rfl
    have hinvBad : GhostBoundaryInv k.succ gsBad :=
      ⟨hUlen', hU', by dsimp [gsBad]; omega,
        by unfold OriginalRemovals variableRollsDone; simp only [Fin.val_succ]; dsimp [gsBad]; omega⟩
    have hreachBad := ghostReach_step hcoms k hreach hinvBad (hst_eq ▸ hblk')
    exact missed_original_cannot_finish hripe hcoms hlim hreachBad
      (by unfold OriginalRemovals variableRollsDone; simp only [Fin.val_succ]; dsimp [gsBad]; omega)
      ⟨st2, st3, st4, st5, hst_eq ▸ hSuf, hC, hD, hE⟩

private theorem clean_freeLookup {coms : Fin 113 → ByteArray} {pub : ByteArray} {limits : Fin 8 → ℕ}
    {w T : List ByteArray} {pool : List (Fin 113)} {n pc pb : ℕ}
    {st2 st3 st4 st5 : ExecState}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (hcoms : ∀ j, (coms j).size = 20)
    (hlim : ∀ i, limits i ≤ MAX_PUSH)
    (hpool : pool.length = 103)
    (hreach : ReachableTagsPickBoundary ops ver script coms w ⟨10, by decide⟩
      ⟨[], pool, T, n, pc, pb⟩)
    (hblk : Runs ops ver script tag113FreeLookup
      (GhostPickState.erase coms ⟨[], pool, T, n, pc, pb⟩) st2)
    (hC : Runs ops ver script (segwitDropPool 102) st2 st3)
    (hD : Runs ops ver script (segwitGatesFrom limits 0) st3 st4)
    (hE : Runs ops ver script (segwitOrdTail pub) st4 st5) :
    ∃ y, ∃ idx : ℕ, ∃ hk : idx < pool.length, ∃ H, ∃ pool' : List (Fin 113),
      T[28]? = some y ∧ decodeNum y = some (idx : ℤ) ∧
      (T.eraseIdx 28)[29]? = some H ∧ ops.hash160 H = coms pool[idx] ∧
      pool' = pool.eraseIdx idx ∧
      st2 = mkSt (pool'.map coms ++ T.eraseIdx 28)
        (n + 5) (pc + tag113FreeLookup.size) pb ∧
      pool'.length = 102 := by
  have hblk' := hblk
  dsimp only [GhostPickState.erase] at hblk
  obtain ⟨y, d, X, H, hy, hd, hX, hH, hHash, rfl⟩ := freeLookup_inv hblk
  have h1 := ghost_fixed_roll (U := []) (pool := pool) (T := T) (d := 131) (by omega) (by simp) hy
  simp only [List.length_nil, Nat.zero_add, hpool, show 131 - 103 = 28 by decide] at h1
  rw [h1.2] at hX hH ⊢
  have hXsz : X.size = 20 := by rw [← hHash]; exact hripe (ops.sha256 H)
  obtain ⟨-, hvar⟩ := ghost_var_roll_digest (U := []) (pool := pool) (T := T.eraseIdx 28)
    (by simp) hX hXsz
  rcases hvar with ⟨idx, hk, hdIdx, hXeq, her⟩ | ⟨-, -, her⟩
  · rw [her] at hH ⊢
    have hd_eq : d = idx := by simpa using hdIdx
    subst hd_eq
    have hpool' : (pool.eraseIdx d).length = 102 := by
      simp only [List.length_eraseIdx, hk, ↓reduceIte]; omega
    have hge : ([] : List ByteArray).length + ((pool.eraseIdx d).map coms).length ≤ 131 := by
      simp [hpool']
    have hgetH := getElem?_app3_right (U := []) (M := (pool.eraseIdx d).map coms)
      (T := T.eraseIdx 28) hge
    simp only [List.length_nil, Nat.zero_add, List.length_map, hpool',
      show 131 - 102 = 29 by decide] at hgetH
    rw [hgetH] at hH
    exact ⟨y, d, hk, H, pool.eraseIdx d, h1.1, hd, hH, by rw [hHash, hXeq], rfl, rfl, hpool'⟩
  · exfalso
    let gsBad : GhostPickState :=
      ⟨[], pool, (T.eraseIdx 28).eraseIdx (d - (([] : List ByteArray).length + pool.length)),
        n + 5, pc + tag113FreeLookup.size, pb⟩
    have hst_eq : mkSt ((([] ++ List.map coms pool ++ T).eraseIdx 131).eraseIdx d)
        (n + 5) (pc + tag113FreeLookup.size) pb = gsBad.erase coms := by
      rw [h1.2, her]; rfl
    have hinvBad : GhostBoundaryInv ⟨11, by decide⟩ gsBad :=
      ⟨rfl, by simp [gsBad], by dsimp [gsBad]; omega,
        by unfold OriginalRemovals variableRollsDone; dsimp [gsBad]; omega⟩
    have hreachBad := ghostReach_step hcoms ⟨10, by decide⟩ hreach hinvBad (hst_eq ▸ hblk')
    exact missed_original_cannot_finish hripe hcoms hlim hreachBad
      (by unfold OriginalRemovals variableRollsDone; dsimp [gsBad]; omega)
      ⟨gsBad.erase coms, st3, st4, st5,
        by change Runs _ _ _ (tag113PickSuffix ⟨11, by decide⟩) _ _
           rw [tag113PickSuffix_last, runs_empty_iff], hst_eq ▸ hC, hD, hE⟩

private theorem split_pickSuffix {k : Fin 11} {st st2 : ExecState}
    (h : Runs ops ver script (tag113PickSuffix k.castSucc) st st2) :
    ∃ stNext, Runs ops ver script (tag113PickBlock k) st stNext ∧
      Runs ops ver script (tag113PickSuffix k.succ) stNext st2 := by
  rw [tag113PickSuffix_castSucc k,
    Runs.append_iff (parses_tag113PickBlock k) (parses_tag113PickSuffix k.succ)] at h
  exact h

private theorem tag113PickPhase_size_eq :
    tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
      (tag113Pin23 134 120 149).size + (tag113Lookup 120).size +
      (tag113Pin23 127 123 145).size + (tag113Lookup 123).size +
      (tag113Lookup 125).size + (tag113Lookup 127).size +
      (tag113Lookup 129).size + tag113FreeLookup.size = tag113PickPhase.size := by
  simp only [tag113PickPhase, tag113Pin2_eq, tag113Pin3_eq, concatBytes,
    List.foldl_cons, List.foldl_nil, ByteArray.size_append, ByteArray.size_empty, Nat.zero_add]

/-- **Pick-phase soundness for `tags-80` (`Tag113PickSound`).**
Proves witness length 44, excludes any out-of-pool variable `OP_ROLL` via
`missed_original_cannot_finish`, extracts `es : Fin 8 → Fin 113`, `tags : Fin 3 → Fin 113`,
decoded witness depths `nums : Fin 8 → ℕ` (allowing nonminimal encodings), `tagPoolRun` acceptance,
all 11 commitment equalities, and the exact post-cleanup state entering `segwitGatesFrom`. -/
theorem tag113_pick_sound : Tag113PickSound := by
  intro ops coms pub limits w hripe hcoms hpub hlim hacc
  rw [evalSegwitV0_true_iff] at hacc
  obtain ⟨-, -, -, st5, top, hrun, -, hstk, htop⟩ := hacc
  have hwlen : w.length = 44 := tag113_run_witness_len hcoms hpub hlim hrun hstk
  refine ⟨hwlen, ?_⟩
  rw [tag113_run_phases hcoms hpub hlim] at hrun
  obtain ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩ := hrun
  have hpc1 := hA.pc
  have hpc2 := hB.pc
  have hpc3 := hC.pc
  have hA_orig := hA
  rw [segwitPushComs_eq] at hA
  have hA' := runs_pushes_inv (by
    intro b hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    rw [hcoms]; decide) hA
  have hrev : (List.map coms (List.finRange 113).reverse).reverse =
      (List.finRange 113).map coms := by
    rw [← List.map_reverse, List.reverse_reverse]
  rw [hrev] at hA'
  have hw44 : w = wit44 w := list_eq_wit44 hwlen
  let gs0 : GhostPickState :=
    ⟨[], List.finRange 113, wit44 w, 0, (segwitPushComs coms).size, 0⟩
  have hst1_eq : st1 = gs0.erase coms := by
    rw [hA', hw44]
    simp [gs0, GhostPickState.erase, segwitPushComs_eq]
  have hreach0 : ReachableTagsPickBoundary ops .witnessV0 (tag113Script coms pub limits) coms w
      ⟨0, by decide⟩ gs0 := by
    refine ⟨⟨rfl, by simp [gs0], by simp [gs0], by simp [OriginalRemovals, gs0]⟩, ?_⟩
    rw [tag113PickPrefix_zero, ByteArray.append_empty, ← hst1_eq]
    exact hA_orig
  rw [hst1_eq] at hB
  have hSuf0 : Runs ops .witnessV0 (tag113Script coms pub limits)
      (tag113PickSuffix ⟨0, by decide⟩) (gs0.erase coms) st2 := hB
  -- Block 0: Pin 1
  obtain ⟨sb1, hb0, hSuf1⟩ := split_pickSuffix (k := ⟨0, by decide⟩) hSuf0
  obtain ⟨x7, x1, x0, a0, a1, a6, dt0, idx_t0, hk_t0, tag0, p1, hx7, hx1, hx0, ha0, ha1, ha6,
    hdt0, hdt0_idx, htag0, hR0, hp1_eq, rfl, hreach1, hp1_len⟩ :=
    clean_pin1 hripe hcoms hlim (by simp) hreach0 hb0 hSuf1 hC hD hE
  obtain rfl : x7 = tagWitNum w 6 := (Option.some.inj hx7).symm
  obtain rfl : x1 = tagWitNum w 1 := (Option.some.inj hx1).symm
  obtain rfl : x0 = tagWitNum w 0 := (Option.some.inj hx0).symm
  obtain rfl : tag0 = tagWitTag w 0 := (Option.some.inj htag0).symm
  rw [wit44_to_T1] at hSuf1 hreach1
  let t0 := (List.finRange 113)[idx_t0]'hk_t0
  -- Block 1: Position 0 (`tag113Lookup 115`)
  obtain ⟨sb2, hb1, hSuf2⟩ := split_pickSuffix (k := ⟨1, by decide⟩) hSuf1
  obtain ⟨d0, idx_e0, hk_e0, H0, p2, hd0, hd0_idx, hH0, hHash0, hp2_eq, rfl, hreach2, hp2_len⟩ :=
    clean_lookup (k := ⟨1, by decide⟩) (dPick := 115) hripe hcoms hlim rfl (by omega) (by omega)
      rfl hp1_len (by simp [hp1_len]) hreach1 hb1 hSuf2 hC hD hE
  obtain rfl : H0 = tagWitH w 0 := (Option.some.inj hH0).symm
  let e0 := p1[idx_e0]'hk_e0
  -- Block 2: Position 1 (`tag113Lookup 117`)
  obtain ⟨sb3, hb2, hSuf3⟩ := split_pickSuffix (k := ⟨2, by decide⟩) hSuf2
  obtain ⟨d1, idx_e1, hk_e1, H1, p3, hd1, hd1_idx, hH1, hHash1, hp3_eq, rfl, hreach3, hp3_len⟩ :=
    clean_lookup (k := ⟨2, by decide⟩) (dPick := 117) hripe hcoms hlim rfl (by omega) (by omega)
      rfl hp2_len (by simp [hp2_len]) hreach2 hb2 hSuf3 hC hD hE
  obtain rfl : H1 = tagWitH w 1 := (Option.some.inj hH1).symm
  let e1 := p2[idx_e1]'hk_e1
  -- Block 3: Pin 2 (`tag113Pin2`)
  obtain ⟨sb4, hb3, hSuf4⟩ := split_pickSuffix (k := ⟨3, by decide⟩) hSuf3
  obtain ⟨x5, x2, a2, a5, dt1, idx_t1, hk_t1, tag1, p4, hx5, hx2, ha2, ha5, hdt1, hdt1_idx, htag1,
    hR1, hp4_eq, rfl, hreach4, hp4_len⟩ :=
    clean_pin23 (k := ⟨3, by decide⟩) (d1 := 134) (d2 := 120) (dTag := 149)
      hripe hcoms hlim rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp) (by simp) (by simp) rfl hp3_len hreach3 hb3 hSuf4 hC hD hE
  simp only [List.length_cons, List.length_nil] at hx5 hx2 htag1 hreach4 hSuf4 hdt1_idx
  obtain rfl : x5 = tagWitNum w 5 := (Option.some.inj hx5).symm
  obtain rfl : x2 = tagWitNum w 2 := (Option.some.inj hx2).symm
  obtain rfl : tag1 = tagWitTag w 1 := (Option.some.inj htag1).symm
  change ReachableTagsPickBoundary _ _ _ _ _ _ ⟨_, _, (((witT1 w).eraseIdx 23).eraseIdx 8).eraseIdx 36, _, _, _⟩ at hreach4
  change Runs _ _ _ _ (GhostPickState.erase coms ⟨_, _, (((witT1 w).eraseIdx 23).eraseIdx 8).eraseIdx 36, _, _, _⟩) _ at hSuf4
  rw [witT1_to_T2] at hreach4 hSuf4
  let t1 := p3[idx_t1]'hk_t1
  -- Block 4: Position 2 (`tag113Lookup 120`)
  obtain ⟨sb5, hb4, hSuf5⟩ := split_pickSuffix (k := ⟨4, by decide⟩) hSuf4
  obtain ⟨d2, idx_e2, hk_e2, H2, p5, hd2, hd2_idx, hH2, hHash2, hp5_eq, rfl, hreach5, hp5_len⟩ :=
    clean_lookup (k := ⟨4, by decide⟩) (dPick := 120) hripe hcoms hlim rfl (by omega) (by omega)
      rfl hp4_len (by simp [hp4_len]) hreach4 hb4 hSuf5 hC hD hE
  simp only [List.length_cons, List.length_nil] at hH2
  obtain rfl : H2 = tagWitH w 2 := (Option.some.inj hH2).symm
  let e2 := p4[idx_e2]'hk_e2
  -- Block 5: Pin 3 (`tag113Pin3`)
  obtain ⟨sb6, hb5, hSuf6⟩ := split_pickSuffix (k := ⟨5, by decide⟩) hSuf5
  obtain ⟨x4, x3, a3, a4, dt2, idx_t2, hk_t2, tag2, p6, hx4, hx3, ha3, ha4, hdt2, hdt2_idx, htag2,
    hR2, hp6_eq, rfl, hreach6, hp6_len⟩ :=
    clean_pin23 (k := ⟨5, by decide⟩) (d1 := 127) (d2 := 123) (dTag := 145)
      hripe hcoms hlim rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp) (by simp) (by simp) rfl hp5_len hreach5 hb5 hSuf6 hC hD hE
  simp only [List.length_cons, List.length_nil] at hx4 hx3 htag2 hreach6 hSuf6 hdt2_idx
  obtain rfl : x4 = tagWitNum w 4 := (Option.some.inj hx4).symm
  obtain rfl : x3 = tagWitNum w 3 := (Option.some.inj hx3).symm
  obtain rfl : tag2 = tagWitTag w 2 := (Option.some.inj htag2).symm
  change ReachableTagsPickBoundary _ _ _ _ _ _ ⟨_, _, (((witT2 w).eraseIdx 17).eraseIdx 12).eraseIdx 33, _, _, _⟩ at hreach6
  change Runs _ _ _ _ (GhostPickState.erase coms ⟨_, _, (((witT2 w).eraseIdx 17).eraseIdx 12).eraseIdx 33, _, _, _⟩) _ at hSuf6
  rw [witT2_to_T3] at hreach6 hSuf6
  let t2 := p5[idx_t2]'hk_t2
  -- Block 6: Position 3 (`tag113Lookup 123`)
  obtain ⟨sb7, hb6, hSuf7⟩ := split_pickSuffix (k := ⟨6, by decide⟩) hSuf6
  obtain ⟨d3, idx_e3, hk_e3, H3, p7, hd3, hd3_idx, hH3, hHash3, hp7_eq, rfl, hreach7, hp7_len⟩ :=
    clean_lookup (k := ⟨6, by decide⟩) (dPick := 123) hripe hcoms hlim rfl (by omega) (by omega)
      rfl hp6_len (by simp [hp6_len]) hreach6 hb6 hSuf7 hC hD hE
  simp only [List.length_cons, List.length_nil] at hH3
  obtain rfl : H3 = tagWitH w 3 := (Option.some.inj hH3).symm
  let e3 := p6[idx_e3]'hk_e3
  -- Block 7: Position 4 (`tag113Lookup 125`)
  obtain ⟨sb8, hb7, hSuf8⟩ := split_pickSuffix (k := ⟨7, by decide⟩) hSuf7
  obtain ⟨d4, idx_e4, hk_e4, H4, p8, hd4, hd4_idx, hH4, hHash4, hp8_eq, rfl, hreach8, hp8_len⟩ :=
    clean_lookup (k := ⟨7, by decide⟩) (dPick := 125) hripe hcoms hlim rfl (by omega) (by omega)
      rfl hp7_len (by simp [hp7_len]) hreach7 hb7 hSuf8 hC hD hE
  simp only [List.length_cons, List.length_nil] at hH4
  obtain rfl : H4 = tagWitH w 4 := (Option.some.inj hH4).symm
  let e4 := p7[idx_e4]'hk_e4
  -- Block 8: Position 5 (`tag113Lookup 127`)
  obtain ⟨sb9, hb8, hSuf9⟩ := split_pickSuffix (k := ⟨8, by decide⟩) hSuf8
  obtain ⟨d5, idx_e5, hk_e5, H5, p9, hd5, hd5_idx, hH5, hHash5, hp9_eq, rfl, hreach9, hp9_len⟩ :=
    clean_lookup (k := ⟨8, by decide⟩) (dPick := 127) hripe hcoms hlim rfl (by omega) (by omega)
      rfl hp8_len (by simp [hp8_len]) hreach8 hb8 hSuf9 hC hD hE
  simp only [List.length_cons, List.length_nil] at hH5
  obtain rfl : H5 = tagWitH w 5 := (Option.some.inj hH5).symm
  let e5 := p8[idx_e5]'hk_e5
  -- Block 9: Position 6 (`tag113Lookup 129`)
  obtain ⟨sb10, hb9, hSuf10⟩ := split_pickSuffix (k := ⟨9, by decide⟩) hSuf9
  obtain ⟨d6, idx_e6, hk_e6, H6, p10, hd6, hd6_idx, hH6, hHash6, hp10_eq, rfl, hreach10, hp10_len⟩ :=
    clean_lookup (k := ⟨9, by decide⟩) (dPick := 129) hripe hcoms hlim rfl (by omega) (by omega)
      rfl hp9_len (by simp [hp9_len]) hreach9 hb9 hSuf10 hC hD hE
  simp only [List.length_nil] at hH6
  obtain rfl : H6 = tagWitH w 6 := (Option.some.inj hH6).symm
  let e6 := p9[idx_e6]'hk_e6
  -- Block 10: Position 7 (`tag113FreeLookup`)
  obtain ⟨sb11, hb10, hSuf11⟩ := split_pickSuffix (k := ⟨10, by decide⟩) hSuf10
  change Runs _ _ _ (tag113PickSuffix ⟨11, by decide⟩) sb11 st2 at hSuf11
  rw [tag113PickSuffix_last, runs_empty_iff] at hSuf11
  subst hSuf11
  obtain ⟨y7, idx_e7, hk_e7, H7, p11, hy7, hd7, hH7, hHash7, hp11_eq, rfl, hp11_len⟩ :=
    clean_freeLookup hripe hcoms hlim hp10_len hreach10 hb10 hC hD hE
  obtain rfl : y7 = tagWitNum w 7 := (Option.some.inj hy7).symm
  obtain rfl : H7 = tagWitH w 7 := (Option.some.inj hH7).symm
  rw [witT3_to_gates] at hC hpc2 hpc3
  let e7 := p10[idx_e7]'hk_e7
  -- Unify decoded numbers with arithmetic variables
  have ha0' : a0 = (d0 : ℤ) := Option.some.inj (ha0.symm.trans hd0)
  have ha1' : a1 = (d1 : ℤ) := Option.some.inj (ha1.symm.trans hd1)
  have ha2' : a2 = (d2 : ℤ) := Option.some.inj (ha2.symm.trans hd2)
  have ha3' : a3 = (d3 : ℤ) := Option.some.inj (ha3.symm.trans hd3)
  have ha4' : a4 = (d4 : ℤ) := Option.some.inj (ha4.symm.trans hd4)
  have ha5' : a5 = (d5 : ℤ) := Option.some.inj (ha5.symm.trans hd5)
  have ha6' : a6 = (d6 : ℤ) := Option.some.inj (ha6.symm.trans hd6)
  subst ha0' ha1' ha2' ha3' ha4' ha5' ha6'
  let es : Fin 8 → Fin 113 := ![e0, e1, e2, e3, e4, e5, e6, e7]
  let tags : Fin 3 → Fin 113 := ![t0, t1, t2]
  let nums : Fin 8 → ℕ := ![d0, d1, d2, d3, d4, d5, d6, idx_e7]
  have hdepth : PQSB.tagPoolRunDepth (List.finRange 113) nums = some (es, tags, p11) := by
    unfold PQSB.tagPoolRunDepth
    have ht1 : PQSB.takeAtIdx (List.finRange 113) (PQSB.tagJoin1 nums) = some (t0, p1) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx_t0, by simp [PQSB.tagJoin1, nums]; omega,
        List.getElem?_eq_getElem hk_t0, hp1_eq⟩
    have he0 : PQSB.takeAtIdx p1 (PQSB.tagDepth nums 0) = some (e0, p2) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx_e0, by simp [PQSB.tagDepth, PQSB.tagAbove, nums] at hd0_idx ⊢; omega,
        List.getElem?_eq_getElem hk_e0, hp2_eq⟩
    have he1 : PQSB.takeAtIdx p2 (PQSB.tagDepth nums 1) = some (e1, p3) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx_e1, by simp [PQSB.tagDepth, PQSB.tagAbove, nums] at hd1_idx ⊢; omega,
        List.getElem?_eq_getElem hk_e1, hp3_eq⟩
    have ht2 : PQSB.takeAtIdx p3 (PQSB.tagJoin2 nums) = some (t1, p4) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx_t1, by
          unfold PQSB.tagJoin2
          change (((d5 : ℤ) - d2).natAbs : ℤ) - 3 = (idx_t1 : ℤ)
          omega,
        List.getElem?_eq_getElem hk_t1, hp4_eq⟩
    have he2 : PQSB.takeAtIdx p4 (PQSB.tagDepth nums 2) = some (e2, p5) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx_e2, by simp [PQSB.tagDepth, PQSB.tagAbove, nums] at hd2_idx ⊢; omega,
        List.getElem?_eq_getElem hk_e2, hp5_eq⟩
    have ht3 : PQSB.takeAtIdx p5 (PQSB.tagJoin3 nums) = some (t2, p6) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx_t2, by
          unfold PQSB.tagJoin3
          change (((d4 : ℤ) - d3).natAbs : ℤ) - 4 = (idx_t2 : ℤ)
          omega,
        List.getElem?_eq_getElem hk_t2, hp6_eq⟩
    have he3 : PQSB.takeAtIdx p6 (PQSB.tagDepth nums 3) = some (e3, p7) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx_e3, by simp [PQSB.tagDepth, PQSB.tagAbove, nums] at hd3_idx ⊢; omega,
        List.getElem?_eq_getElem hk_e3, hp7_eq⟩
    have he4 : PQSB.takeAtIdx p7 (PQSB.tagDepth nums 4) = some (e4, p8) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx_e4, by simp [PQSB.tagDepth, PQSB.tagAbove, nums] at hd4_idx ⊢; omega,
        List.getElem?_eq_getElem hk_e4, hp8_eq⟩
    have he5 : PQSB.takeAtIdx p8 (PQSB.tagDepth nums 5) = some (e5, p9) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx_e5, by simp [PQSB.tagDepth, PQSB.tagAbove, nums] at hd5_idx ⊢; omega,
        List.getElem?_eq_getElem hk_e5, hp9_eq⟩
    have he6 : PQSB.takeAtIdx p9 (PQSB.tagDepth nums 6) = some (e6, p10) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx_e6, by simp [PQSB.tagDepth, PQSB.tagAbove, nums] at hd6_idx ⊢; omega,
        List.getElem?_eq_getElem hk_e6, hp10_eq⟩
    have he7 : PQSB.takeAtIdx p10 (PQSB.tagDepth nums 7) = some (e7, p11) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx_e7, by simp [PQSB.tagDepth, PQSB.tagAbove, nums],
        List.getElem?_eq_getElem hk_e7, hp11_eq⟩
    rw [ht1, Option.bind_some, he0, Option.bind_some, he1, Option.bind_some,
      ht2, Option.bind_some, he2, Option.bind_some, ht3, Option.bind_some,
      he3, Option.bind_some, he4, Option.bind_some, he5, Option.bind_some,
      he6, Option.bind_some, he7, Option.map_some]
  have hpoolRun : PQSB.tagPoolRun (List.finRange 113) es tags = some (nums, p11) :=
    PQSB.tagPoolRun_of_depth (List.nodup_finRange 113) hdepth
  obtain ⟨-, rfl⟩ := dropPool_inv hC
  have hst3_eq :
      mkSt ((p11.map coms ++ (witGroups 0 w 0 8 ++ [tagWitOrdSig w])).drop 102)
        (0 + 10 + 4 + 4 + 9 + 4 + 9 + 4 + 4 + 4 + 4 + 5 + 102 / 2 + 102 % 2)
        ((segwitPushComs coms).size + tag113Pin1.size + (tag113Lookup 115).size +
          (tag113Lookup 117).size + (tag113Pin23 134 120 149).size + (tag113Lookup 120).size +
          (tag113Pin23 127 123 145).size + (tag113Lookup 123).size + (tag113Lookup 125).size +
          (tag113Lookup 127).size + (tag113Lookup 129).size + tag113FreeLookup.size +
          (segwitDropPool 102).size) 0 =
      mkSt (witGroups 0 w 0 8 ++ [tagWitOrdSig w]) 112 (tag113Prefix coms).size 0 := by
    have hdrop : (p11.map coms ++ (witGroups 0 w 0 8 ++ [tagWitOrdSig w])).drop 102 =
        witGroups 0 w 0 8 ++ [tagWitOrdSig w] :=
      List.drop_left' (by rw [List.length_map, hp11_len])
    have hpc_eq :
        (segwitPushComs coms).size + tag113Pin1.size + (tag113Lookup 115).size +
          (tag113Lookup 117).size + (tag113Pin23 134 120 149).size + (tag113Lookup 120).size +
          (tag113Pin23 127 123 145).size + (tag113Lookup 123).size + (tag113Lookup 125).size +
          (tag113Lookup 127).size + (tag113Lookup 129).size + tag113FreeLookup.size +
          (segwitDropPool 102).size = (tag113Prefix coms).size := by
      have hpre : (tag113Prefix coms).size =
          (segwitPushComs coms).size + tag113PickPhase.size + (segwitDropPool 102).size := by
        simp only [tag113Prefix, ByteArray.size_append]
      rw [hpre, ← tag113PickPhase_size_eq]
      simp only [Nat.add_assoc]
    exact mkSt_eq hdrop (by decide) hpc_eq rfl
  have hD' : Runs ops .witnessV0 (tag113Script coms pub limits) (segwitGatesFrom limits 0)
      (mkSt (witGroups 0 w 0 8 ++ [tagWitOrdSig w]) 112 (tag113Prefix coms).size 0) st4 := by
    rw [← hst3_eq]
    exact hD
  refine ⟨es, tags, nums, p11, st4, st5, top, hpoolRun, ?_, ?_, ?_, hD', hE, hstk, htop⟩
  · intro i; fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
    · exact hd5
    · exact hd6
    · exact hd7
  · intro i; fin_cases i
    · exact hHash0
    · exact hHash1
    · exact hHash2
    · exact hHash3
    · exact hHash4
    · exact hHash5
    · exact hHash6
    · exact hHash7
  · intro k; fin_cases k
    · exact hR0
    · exact hR1
    · exact hR2

/-! ### Section 6: Forward execution (`tag113_pick_run : Tag113PickRun`) -/

private theorem concat_pickBlocks_run {S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : Stack}
    {n pc pb : ℕ}
    (h0 : Runs ops ver script tag113Pin1 (mkSt S0 n pc pb)
      (mkSt S1 (n + 10) (pc + tag113Pin1.size) pb))
    (h1 : Runs ops ver script (tag113Lookup 115) (mkSt S1 (n + 10) (pc + tag113Pin1.size) pb)
      (mkSt S2 (n + 14) (pc + tag113Pin1.size + (tag113Lookup 115).size) pb))
    (h2 : Runs ops ver script (tag113Lookup 117)
      (mkSt S2 (n + 14) (pc + tag113Pin1.size + (tag113Lookup 115).size) pb)
      (mkSt S3 (n + 18) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size) pb))
    (h3 : Runs ops ver script tag113Pin2
      (mkSt S3 (n + 18) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size) pb)
      (mkSt S4 (n + 27) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size) pb))
    (h4 : Runs ops ver script (tag113Lookup 120)
      (mkSt S4 (n + 27) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size) pb)
      (mkSt S5 (n + 31) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size) pb))
    (h5 : Runs ops ver script tag113Pin3
      (mkSt S5 (n + 31) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size) pb)
      (mkSt S6 (n + 40) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size) pb))
    (h6 : Runs ops ver script (tag113Lookup 123)
      (mkSt S6 (n + 40) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size) pb)
      (mkSt S7 (n + 44) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size) pb))
    (h7 : Runs ops ver script (tag113Lookup 125)
      (mkSt S7 (n + 44) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size) pb)
      (mkSt S8 (n + 48) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
        (tag113Lookup 125).size) pb))
    (h8 : Runs ops ver script (tag113Lookup 127)
      (mkSt S8 (n + 48) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
        (tag113Lookup 125).size) pb)
      (mkSt S9 (n + 52) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
        (tag113Lookup 125).size + (tag113Lookup 127).size) pb))
    (h9 : Runs ops ver script (tag113Lookup 129)
      (mkSt S9 (n + 52) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
        (tag113Lookup 125).size + (tag113Lookup 127).size) pb)
      (mkSt S10 (n + 56) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
        (tag113Lookup 125).size + (tag113Lookup 127).size + (tag113Lookup 129).size) pb))
    (h10 : Runs ops ver script tag113FreeLookup
      (mkSt S10 (n + 56) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
        (tag113Lookup 125).size + (tag113Lookup 127).size + (tag113Lookup 129).size) pb)
      (mkSt S11 (n + 61) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
        (tag113Lookup 125).size + (tag113Lookup 127).size + (tag113Lookup 129).size +
        tag113FreeLookup.size) pb)) :
    Runs ops ver script tag113PickPhase (mkSt S0 n pc pb)
      (mkSt S11 (n + 61) (pc + tag113PickPhase.size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
    tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
    (tag113Lookup 125).size + (tag113Lookup 127).size + (tag113Lookup 129).size +
    tag113FreeLookup.size, ?_⟩
  have h10' := (Runs.append_iff (parses_tag113PickBlock ⟨10, by decide⟩)
      (parses_tag113PickSuffix (⟨10, by decide⟩ : Fin 11).succ)).mpr
      ⟨_, h10, by
        change Runs _ _ _ (tag113PickSuffix ⟨11, by decide⟩) _ _
        rw [tag113PickSuffix_last, runs_empty_iff]⟩
  rw [← tag113PickSuffix_castSucc ⟨10, by decide⟩] at h10'
  have h9' := (Runs.append_iff (parses_tag113PickBlock ⟨9, by decide⟩)
      (parses_tag113PickSuffix (⟨9, by decide⟩ : Fin 11).succ)).mpr ⟨_, h9, h10'⟩
  rw [← tag113PickSuffix_castSucc ⟨9, by decide⟩] at h9'
  have h8' := (Runs.append_iff (parses_tag113PickBlock ⟨8, by decide⟩)
      (parses_tag113PickSuffix (⟨8, by decide⟩ : Fin 11).succ)).mpr ⟨_, h8, h9'⟩
  rw [← tag113PickSuffix_castSucc ⟨8, by decide⟩] at h8'
  have h7' := (Runs.append_iff (parses_tag113PickBlock ⟨7, by decide⟩)
      (parses_tag113PickSuffix (⟨7, by decide⟩ : Fin 11).succ)).mpr ⟨_, h7, h8'⟩
  rw [← tag113PickSuffix_castSucc ⟨7, by decide⟩] at h7'
  have h6' := (Runs.append_iff (parses_tag113PickBlock ⟨6, by decide⟩)
      (parses_tag113PickSuffix (⟨6, by decide⟩ : Fin 11).succ)).mpr ⟨_, h6, h7'⟩
  rw [← tag113PickSuffix_castSucc ⟨6, by decide⟩] at h6'
  have h5' := (Runs.append_iff (parses_tag113PickBlock ⟨5, by decide⟩)
      (parses_tag113PickSuffix (⟨5, by decide⟩ : Fin 11).succ)).mpr ⟨_, h5, h6'⟩
  rw [← tag113PickSuffix_castSucc ⟨5, by decide⟩] at h5'
  have h4' := (Runs.append_iff (parses_tag113PickBlock ⟨4, by decide⟩)
      (parses_tag113PickSuffix (⟨4, by decide⟩ : Fin 11).succ)).mpr ⟨_, h4, h5'⟩
  rw [← tag113PickSuffix_castSucc ⟨4, by decide⟩] at h4'
  have h3' := (Runs.append_iff (parses_tag113PickBlock ⟨3, by decide⟩)
      (parses_tag113PickSuffix (⟨3, by decide⟩ : Fin 11).succ)).mpr ⟨_, h3, h4'⟩
  rw [← tag113PickSuffix_castSucc ⟨3, by decide⟩] at h3'
  have h2' := (Runs.append_iff (parses_tag113PickBlock ⟨2, by decide⟩)
      (parses_tag113PickSuffix (⟨2, by decide⟩ : Fin 11).succ)).mpr ⟨_, h2, h3'⟩
  rw [← tag113PickSuffix_castSucc ⟨2, by decide⟩] at h2'
  have h1' := (Runs.append_iff (parses_tag113PickBlock ⟨1, by decide⟩)
      (parses_tag113PickSuffix (⟨1, by decide⟩ : Fin 11).succ)).mpr ⟨_, h1, h2'⟩
  rw [← tag113PickSuffix_castSucc ⟨1, by decide⟩] at h1'
  have h0' := (Runs.append_iff (parses_tag113PickBlock ⟨0, by decide⟩)
      (parses_tag113PickSuffix (⟨0, by decide⟩ : Fin 11).succ)).mpr ⟨_, h0, h1'⟩
  rw [← tag113PickSuffix_castSucc ⟨0, by decide⟩] at h0'
  exact h0'

private theorem getElem?_app3_pool {coms : Fin 113 → ByteArray} {U T : List ByteArray}
    {pool : List (Fin 113)} {idx : ℕ} {e : Fin 113} (hget : pool[idx]? = some e) :
    (U ++ pool.map coms ++ T)[U.length + idx]? = some (coms e) := by
  have hk : idx < pool.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [getElem?_app3_mid (by omega) (by simp; omega), Nat.add_sub_cancel_left,
    List.getElem?_map, hget]
  rfl

private theorem eraseIdx_app3_pool {coms : Fin 113 → ByteArray} {U T : List ByteArray}
    {pool pool' : List (Fin 113)} {idx : ℕ} {e : Fin 113} (hget : pool[idx]? = some e)
    (hpeq : pool' = pool.eraseIdx idx) :
    (U ++ pool.map coms ++ T).eraseIdx (U.length + idx) =
      U ++ pool'.map coms ++ T := by
  subst hpeq
  have hk : idx < pool.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [eraseIdx_app3_mid (by omega) (by simp; omega), Nat.add_sub_cancel_left, List.eraseIdx_map]

/-- **Forward execution of `tag113PickPhase` (`Tag113PickRun`).**
Used by `tag113_complete` to establish completeness on any honest witness accepted by
`PQSB.tagPoolRun`. -/
theorem tag113_pick_run : Tag113PickRun := by
  intro ops ver script coms w es ts nums rest n pc pb hwlen hrun hnums hH hT hn
  have hle : ∀ ℓ : Fin 8, nums ℓ ≤ 113 := fun ℓ => by
    have := PQSB.tagPoolRun_numbers_le hrun ℓ
    simpa using this
  have hdepth := PQSB.tagPoolRunDepth_of_tagPoolRun hrun
  unfold PQSB.tagPoolRunDepth at hdepth
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hdepth
  obtain ⟨⟨t0, P1⟩, ht0, ⟨e0, P2⟩, he0, ⟨e1, P3⟩, he1, ⟨t1, P4⟩, ht1, ⟨e2, P5⟩, he2,
    ⟨t2, P6⟩, ht2, ⟨e3, P7⟩, he3, ⟨e4, P8⟩, he4, ⟨e5, P9⟩, he5, ⟨e6, P10⟩, he6,
    ⟨e7, P11⟩, he7, hesEq, htsEq, rfl⟩ := hdepth
  dsimp only at ht0 he0 he1 ht1 he2 ht2 he3 he4 he5 he6 he7 hesEq htsEq
  have hes' : ∀ i : Fin 8, ![e0, e1, e2, e3, e4, e5, e6, e7] i = es i := fun i => congrFun hesEq i
  have hts' : ∀ k : Fin 3, ![t0, t1, t2] k = ts k := fun k => congrFun htsEq k
  obtain ⟨kt0, hkt0, hget_t0, hP1⟩ := takeAtIdx_eq_some_iff.mp ht0
  obtain ⟨ke0, hke0, hget_e0, hP2⟩ := takeAtIdx_eq_some_iff.mp he0
  obtain ⟨ke1, hke1, hget_e1, hP3⟩ := takeAtIdx_eq_some_iff.mp he1
  obtain ⟨kt1, hkt1, hget_t1, hP4⟩ := takeAtIdx_eq_some_iff.mp ht1
  obtain ⟨ke2, hke2, hget_e2, hP5⟩ := takeAtIdx_eq_some_iff.mp he2
  obtain ⟨kt2, hkt2, hget_t2, hP6⟩ := takeAtIdx_eq_some_iff.mp ht2
  obtain ⟨ke3, hke3, hget_e3, hP7⟩ := takeAtIdx_eq_some_iff.mp he3
  obtain ⟨ke4, hke4, hget_e4, hP8⟩ := takeAtIdx_eq_some_iff.mp he4
  obtain ⟨ke5, hke5, hget_e5, hP9⟩ := takeAtIdx_eq_some_iff.mp he5
  obtain ⟨ke6, hke6, hget_e6, hP10⟩ := takeAtIdx_eq_some_iff.mp he6
  obtain ⟨ke7, hke7, hget_e7, hP11⟩ := takeAtIdx_eq_some_iff.mp he7
  let P0 := List.finRange 113
  have hp0 : P0.length = 113 := List.length_finRange
  have hp1 : P1.length = 112 := by
    have := length_eraseIdx_of_getElem? hget_t0; rw [List.length_finRange] at this; rw [hP1]; omega
  have hp2 : P2.length = 111 := by have := length_eraseIdx_of_getElem? hget_e0; rw [hP2]; omega
  have hp3 : P3.length = 110 := by have := length_eraseIdx_of_getElem? hget_e1; rw [hP3]; omega
  have hp4 : P4.length = 109 := by have := length_eraseIdx_of_getElem? hget_t1; rw [hP4]; omega
  have hp5 : P5.length = 108 := by have := length_eraseIdx_of_getElem? hget_e2; rw [hP5]; omega
  have hp6 : P6.length = 107 := by have := length_eraseIdx_of_getElem? hget_t2; rw [hP6]; omega
  have hp7 : P7.length = 106 := by have := length_eraseIdx_of_getElem? hget_e3; rw [hP7]; omega
  have hp8 : P8.length = 105 := by have := length_eraseIdx_of_getElem? hget_e4; rw [hP8]; omega
  have hp9 : P9.length = 104 := by have := length_eraseIdx_of_getElem? hget_e5; rw [hP9]; omega
  have hp10 : P10.length = 103 := by have := length_eraseIdx_of_getElem? hget_e6; rw [hP10]; omega
  have hp11 : P11.length = 102 := by have := length_eraseIdx_of_getElem? hget_e7; rw [hP11]; omega
  -- Tail snapshots after each destructive fixed fetch
  let T0 := wit44 w
  let T1 := witT1 w
  let T2 := witT2 w
  let T3 := witT3 w
  let T4 := witGroups 0 w 0 8 ++ [tagWitOrdSig w]
  have hnums' : ∀ i : Fin 8, decodeNum (tagWitNum w i) = some (nums i : ℤ) :=
    fun i => by simpa using hnums i
  have hw44 : w = T0 := list_eq_wit44 hwlen
  have hstart : P0.map coms ++ w = P0.map coms ++ T0 := by rw [hw44]
  change Runs ops ver script tag113PickPhase (mkSt (P0.map coms ++ w) n pc pb)
    (mkSt (P11.map coms ++ T4) (n + 61) (pc + tag113PickPhase.size) pb)
  rw [hstart]
  -- Block 0: Pin 1
  have hb0 : Runs ops ver script tag113Pin1
      (mkSt (P0.map coms ++ T0) n pc pb)
      (mkSt ([tagWitNum w 0, tagWitNum w 1, tagWitNum w 6] ++ P1.map coms ++ T1)
        (n + 10) (pc + tag113Pin1.size) pb) := by
    have h0_1 : (P0.map coms ++ T0)[143]? = some (tagWitNum w 6) := by
      rw [List.getElem?_append_right (by simp [hp0])]; simp [hp0]; rfl
    have he0_1 : (P0.map coms ++ T0).eraseIdx 143 = P0.map coms ++ T0.eraseIdx 30 := by
      rw [List.eraseIdx_append_of_length_le (by simp [hp0])]; simp [hp0]
    have h0_2 : ((P0.map coms ++ T0).eraseIdx 143)[118]? = some (tagWitNum w 1) := by
      rw [he0_1, List.getElem?_append_right (by simp [hp0])]; simp [hp0]; rfl
    have he0_2 : ((P0.map coms ++ T0).eraseIdx 143).eraseIdx 118 =
        P0.map coms ++ (T0.eraseIdx 30).eraseIdx 5 := by
      rw [he0_1, List.eraseIdx_append_of_length_le (by simp [hp0])]; simp [hp0]
    have h0_3 : (((P0.map coms ++ T0).eraseIdx 143).eraseIdx 118)[113]? = some (tagWitNum w 0) := by
      rw [he0_2, List.getElem?_append_right (by simp [hp0])]; simp [hp0]; rfl
    have he0_3 : (((P0.map coms ++ T0).eraseIdx 143).eraseIdx 118).eraseIdx 113 =
        P0.map coms ++ ((T0.eraseIdx 30).eraseIdx 5).eraseIdx 0 := by
      rw [he0_2, List.eraseIdx_append_of_length_le (by simp [hp0])]; simp [hp0]
    have hX0 : (tagWitNum w 0 :: tagWitNum w 1 :: tagWitNum w 6 ::
        (((P0.map coms ++ T0).eraseIdx 143).eraseIdx 118).eraseIdx 113)[3 + kt0]? = some (coms t0) := by
      rw [he0_3]
      exact getElem?_app3_pool (U := [tagWitNum w 0, tagWitNum w 1, tagWitNum w 6]) hget_t0
    have heX0 : (tagWitNum w 0 :: tagWitNum w 1 :: tagWitNum w 6 ::
        (((P0.map coms ++ T0).eraseIdx 143).eraseIdx 118).eraseIdx 113).eraseIdx (3 + kt0) =
        [tagWitNum w 0, tagWitNum w 1, tagWitNum w 6] ++ P1.map coms ++
          ((T0.eraseIdx 30).eraseIdx 5).eraseIdx 0 := by
      rw [he0_3]
      exact eraseIdx_app3_pool (U := [tagWitNum w 0, tagWitNum w 1, tagWitNum w 6]) hget_t0 hP1
    have htag0 : ((tagWitNum w 0 :: tagWitNum w 1 :: tagWitNum w 6 ::
        (((P0.map coms ++ T0).eraseIdx 143).eraseIdx 118).eraseIdx 113).eraseIdx (3 + kt0))[154]? =
        some (tagWitTag w 0) := by
      rw [heX0, getElem?_app3_right (by simp [hp1])]; simp [hp1]; rfl
    have hfin0 : (((tagWitNum w 0 :: tagWitNum w 1 :: tagWitNum w 6 ::
        (((P0.map coms ++ T0).eraseIdx 143).eraseIdx 118).eraseIdx 113).eraseIdx (3 + kt0)).eraseIdx 154) =
        [tagWitNum w 0, tagWitNum w 1, tagWitNum w 6] ++ P1.map coms ++ T1 := by
      rw [heX0, eraseIdx_app3_right (by simp [hp1])]; simp only [List.length_cons, List.length_nil,
        List.length_map, hp1]; rfl
    have hrun0 := pin1_run (ops := ops) (ver := ver) (script := script) (n := n) (pc := pc) (pb := pb)
      (d := 3 + kt0) h0_1 h0_2 h0_3 (hnums' 0) (hnums' 1) (hnums' 6)
      (by have := hle 0; have := hle 1; omega)
      (by unfold PQSB.tagJoin1 at hkt0; push_cast; omega)
      (by have := (List.getElem?_eq_some_iff.mp hget_t0).1; rw [List.length_finRange] at this; omega)
      hX0 htag0 (by rw [hT 0, ← hts' 0]; rfl) (by omega)
      (by simp [hp0, T0, wit44, MAX_STACK])
    rw [hfin0] at hrun0
    exact hrun0
  -- Block 1: Position 0 (`tag113Lookup 115`)
  have hb1 : Runs ops ver script (tag113Lookup 115)
      (mkSt ([tagWitNum w 0, tagWitNum w 1, tagWitNum w 6] ++ P1.map coms ++ T1)
        (n + 10) (pc + tag113Pin1.size) pb)
      (mkSt ([tagWitNum w 1, tagWitNum w 6] ++ P2.map coms ++ T1)
        (n + 14) (pc + tag113Pin1.size + (tag113Lookup 115).size) pb) := by
    have hd0 : nums 0 = 2 + ke0 := by simp [PQSB.tagDepth, PQSB.tagAbove] at hke0; omega
    have hX := getElem?_app3_pool (coms := coms) (U := [tagWitNum w 1, tagWitNum w 6]) (T := T1) hget_e0
    have heX := eraseIdx_app3_pool (coms := coms) (U := [tagWitNum w 1, tagWitNum w 6]) (T := T1) hget_e0 hP2
    simp only [List.length_cons, List.length_nil] at hX heX
    have hH0 : (([tagWitNum w 1, tagWitNum w 6] ++ P1.map coms ++ T1).eraseIdx (2 + ke0))[114]? =
        some (tagWitH w 0) := by
      rw [heX, getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have hr := lookup_run (ops := ops) (ver := ver) (script := script) (dPick := 115)
      (n := n + 10) (pc := pc + tag113Pin1.size) (pb := pb)
      (by omega) (by omega) (d := 2 + ke0)
      (by rw [hnums' 0, hd0]) hX hH0 (by rw [hH 0, ← hes' 0]; rfl)
      (by omega) (by simp [hp1, T1, witT1, MAX_STACK])
    rw [heX] at hr
    exact hr
  -- Block 2: Position 1 (`tag113Lookup 117`)
  have hb2 : Runs ops ver script (tag113Lookup 117)
      (mkSt ([tagWitNum w 1, tagWitNum w 6] ++ P2.map coms ++ T1)
        (n + 14) (pc + tag113Pin1.size + (tag113Lookup 115).size) pb)
      (mkSt ([tagWitNum w 6] ++ P3.map coms ++ T1)
        (n + 18) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size) pb) := by
    have hd1 : nums 1 = 1 + ke1 := by simp [PQSB.tagDepth, PQSB.tagAbove] at hke1; omega
    have hX := getElem?_app3_pool (coms := coms) (U := [tagWitNum w 6]) (T := T1) hget_e1
    have heX := eraseIdx_app3_pool (coms := coms) (U := [tagWitNum w 6]) (T := T1) hget_e1 hP3
    simp only [List.length_cons, List.length_nil] at hX heX
    have hH1 : (([tagWitNum w 6] ++ P2.map coms ++ T1).eraseIdx (1 + ke1))[116]? =
        some (tagWitH w 1) := by
      rw [heX, getElem?_app3_right (by simp [hp3])]; simp [hp3]; rfl
    have hr := lookup_run (ops := ops) (ver := ver) (script := script) (dPick := 117)
      (n := n + 14) (pc := pc + tag113Pin1.size + (tag113Lookup 115).size) (pb := pb)
      (by omega) (by omega) (d := 1 + ke1)
      (by rw [hnums' 1, hd1]) hX hH1 (by rw [hH 1, ← hes' 1]; rfl)
      (by omega) (by simp [hp2, T1, witT1, MAX_STACK])
    rw [heX] at hr
    exact hr
  -- Block 3: Pin 2 (`tag113Pin2`)
  have hb3 : Runs ops ver script tag113Pin2
      (mkSt ([tagWitNum w 6] ++ P3.map coms ++ T1)
        (n + 18) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size) pb)
      (mkSt ([tagWitNum w 2, tagWitNum w 5, tagWitNum w 6] ++ P4.map coms ++ T2)
        (n + 27) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size) pb) := by
    have h3_1 : ([tagWitNum w 6] ++ P3.map coms ++ T1)[134]? = some (tagWitNum w 5) := by
      rw [getElem?_app3_right (by simp [hp3])]; simp [hp3]; rfl
    have he3_1 : ([tagWitNum w 6] ++ P3.map coms ++ T1).eraseIdx 134 =
        [tagWitNum w 6] ++ P3.map coms ++ T1.eraseIdx 23 := by
      rw [eraseIdx_app3_right (by simp [hp3])]; simp [hp3]
    have h3_2 : (([tagWitNum w 6] ++ P3.map coms ++ T1).eraseIdx 134)[119]? = some (tagWitNum w 2) := by
      rw [he3_1, getElem?_app3_right (by simp [hp3])]; simp [hp3]; rfl
    have he3_2 : (([tagWitNum w 6] ++ P3.map coms ++ T1).eraseIdx 134).eraseIdx 119 =
        [tagWitNum w 6] ++ P3.map coms ++ (T1.eraseIdx 23).eraseIdx 8 := by
      rw [he3_1, eraseIdx_app3_right (by simp [hp3])]; simp [hp3]
    have hX3 : (tagWitNum w 2 :: tagWitNum w 5 ::
        (([tagWitNum w 6] ++ P3.map coms ++ T1).eraseIdx 134).eraseIdx 119)[3 + kt1]? = some (coms t1) := by
      rw [he3_2]
      exact getElem?_app3_pool (U := [tagWitNum w 2, tagWitNum w 5, tagWitNum w 6]) hget_t1
    have heX3 : (tagWitNum w 2 :: tagWitNum w 5 ::
        (([tagWitNum w 6] ++ P3.map coms ++ T1).eraseIdx 134).eraseIdx 119).eraseIdx (3 + kt1) =
        [tagWitNum w 2, tagWitNum w 5, tagWitNum w 6] ++ P4.map coms ++
          (T1.eraseIdx 23).eraseIdx 8 := by
      rw [he3_2]
      exact eraseIdx_app3_pool (U := [tagWitNum w 2, tagWitNum w 5, tagWitNum w 6]) hget_t1 hP4
    have htag3 : ((tagWitNum w 2 :: tagWitNum w 5 ::
        (([tagWitNum w 6] ++ P3.map coms ++ T1).eraseIdx 134).eraseIdx 119).eraseIdx (3 + kt1))[148]? =
        some (tagWitTag w 1) := by
      rw [heX3, getElem?_app3_right (by simp [hp4])]; simp [hp4]; rfl
    have hfin3 : (((tagWitNum w 2 :: tagWitNum w 5 ::
        (([tagWitNum w 6] ++ P3.map coms ++ T1).eraseIdx 134).eraseIdx 119).eraseIdx (3 + kt1)).eraseIdx 148) =
        [tagWitNum w 2, tagWitNum w 5, tagWitNum w 6] ++ P4.map coms ++ T2 := by
      rw [heX3, eraseIdx_app3_right (by simp [hp4])]; simp only [List.length_cons, List.length_nil,
        List.length_map, hp4]; rfl
    have hr := pin23_run (ops := ops) (ver := ver) (script := script) (d1 := 134) (d2 := 120)
      (dTag := 149) (n := n + 18)
      (pc := pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size) (pb := pb)
      (by omega) (by omega) (by omega) (by omega) (by omega) (d := 3 + kt1)
      h3_1 h3_2 (hnums' 2) (hnums' 5)
      (by have := hle 2; have := hle 5; omega)
      (by unfold PQSB.tagJoin2 at hkt1; omega)
      hX3 htag3 (by rw [hT 1, ← hts' 1]; rfl) (by omega)
      (by simp [hp3, T1, witT1, MAX_STACK])
    rw [hfin3] at hr
    exact hr
  -- Block 4: Position 2 (`tag113Lookup 120`)
  have hb4 : Runs ops ver script (tag113Lookup 120)
      (mkSt ([tagWitNum w 2, tagWitNum w 5, tagWitNum w 6] ++ P4.map coms ++ T2)
        (n + 27) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size) pb)
      (mkSt ([tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ T2)
        (n + 31) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size) pb) := by
    have hd2 : nums 2 = 2 + ke2 := by simp [PQSB.tagDepth, PQSB.tagAbove] at hke2; omega
    have hX := getElem?_app3_pool (coms := coms) (U := [tagWitNum w 5, tagWitNum w 6]) (T := T2) hget_e2
    have heX := eraseIdx_app3_pool (coms := coms) (U := [tagWitNum w 5, tagWitNum w 6]) (T := T2) hget_e2 hP5
    simp only [List.length_cons, List.length_nil] at hX heX
    have hH2 : (([tagWitNum w 5, tagWitNum w 6] ++ P4.map coms ++ T2).eraseIdx (2 + ke2))[119]? =
        some (tagWitH w 2) := by
      rw [heX, getElem?_app3_right (by simp [hp5])]; simp [hp5]; rfl
    have hr := lookup_run (ops := ops) (ver := ver) (script := script) (dPick := 120)
      (n := n + 27)
      (pc := pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size) (pb := pb)
      (by omega) (by omega) (d := 2 + ke2)
      (by rw [hnums' 2, hd2]) hX hH2 (by rw [hH 2, ← hes' 2]; rfl)
      (by omega) (by simp [hp4, T2, witT2, MAX_STACK])
    rw [heX] at hr
    exact hr
  -- Block 5: Pin 3 (`tag113Pin3`)
  have hb5 : Runs ops ver script tag113Pin3
      (mkSt ([tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ T2)
        (n + 31) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size) pb)
      (mkSt ([tagWitNum w 3, tagWitNum w 4, tagWitNum w 5, tagWitNum w 6] ++ P6.map coms ++ T3)
        (n + 40) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size) pb) := by
    have h5_1 : ([tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ T2)[127]? = some (tagWitNum w 4) := by
      rw [getElem?_app3_right (by simp [hp5])]; simp [hp5]; rfl
    have he5_1 : ([tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ T2).eraseIdx 127 =
        [tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ T2.eraseIdx 17 := by
      rw [eraseIdx_app3_right (by simp [hp5])]; simp [hp5]
    have h5_2 : (([tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ T2).eraseIdx 127)[122]? = some (tagWitNum w 3) := by
      rw [he5_1, getElem?_app3_right (by simp [hp5])]; simp [hp5]; rfl
    have he5_2 : (([tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ T2).eraseIdx 127).eraseIdx 122 =
        [tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ (T2.eraseIdx 17).eraseIdx 12 := by
      rw [he5_1, eraseIdx_app3_right (by simp [hp5])]; simp [hp5]
    have hX5 : (tagWitNum w 3 :: tagWitNum w 4 ::
        (([tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ T2).eraseIdx 127).eraseIdx 122)[4 + kt2]? = some (coms t2) := by
      rw [he5_2]
      exact getElem?_app3_pool (U := [tagWitNum w 3, tagWitNum w 4, tagWitNum w 5, tagWitNum w 6]) hget_t2
    have heX5 : (tagWitNum w 3 :: tagWitNum w 4 ::
        (([tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ T2).eraseIdx 127).eraseIdx 122).eraseIdx (4 + kt2) =
        [tagWitNum w 3, tagWitNum w 4, tagWitNum w 5, tagWitNum w 6] ++ P6.map coms ++
          (T2.eraseIdx 17).eraseIdx 12 := by
      rw [he5_2]
      exact eraseIdx_app3_pool (U := [tagWitNum w 3, tagWitNum w 4, tagWitNum w 5, tagWitNum w 6]) hget_t2 hP6
    have htag5 : ((tagWitNum w 3 :: tagWitNum w 4 ::
        (([tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ T2).eraseIdx 127).eraseIdx 122).eraseIdx (4 + kt2))[144]? =
        some (tagWitTag w 2) := by
      rw [heX5, getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have hfin5 : (((tagWitNum w 3 :: tagWitNum w 4 ::
        (([tagWitNum w 5, tagWitNum w 6] ++ P5.map coms ++ T2).eraseIdx 127).eraseIdx 122).eraseIdx (4 + kt2)).eraseIdx 144) =
        [tagWitNum w 3, tagWitNum w 4, tagWitNum w 5, tagWitNum w 6] ++ P6.map coms ++ T3 := by
      rw [heX5, eraseIdx_app3_right (by simp [hp6])]; simp only [List.length_cons, List.length_nil,
        List.length_map, hp6]; rfl
    have hr := pin23_run (ops := ops) (ver := ver) (script := script) (d1 := 127) (d2 := 123)
      (dTag := 145) (n := n + 31)
      (pc := pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size) (pb := pb)
      (by omega) (by omega) (by omega) (by omega) (by omega) (d := 4 + kt2)
      h5_1 h5_2 (hnums' 3) (hnums' 4)
      (by have := hle 3; have := hle 4; omega)
      (by unfold PQSB.tagJoin3 at hkt2; omega)
      hX5 htag5 (by rw [hT 2, ← hts' 2]; rfl) (by omega)
      (by simp [hp5, T2, witT2, MAX_STACK])
    rw [hfin5] at hr
    exact hr
  -- Block 6: Position 3 (`tag113Lookup 123`)
  have hb6 : Runs ops ver script (tag113Lookup 123)
      (mkSt ([tagWitNum w 3, tagWitNum w 4, tagWitNum w 5, tagWitNum w 6] ++ P6.map coms ++ T3)
        (n + 40) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size) pb)
      (mkSt ([tagWitNum w 4, tagWitNum w 5, tagWitNum w 6] ++ P7.map coms ++ T3)
        (n + 44) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size) pb) := by
    have hd3 : nums 3 = 3 + ke3 := by simp [PQSB.tagDepth, PQSB.tagAbove] at hke3; omega
    have hX := getElem?_app3_pool (coms := coms) (U := [tagWitNum w 4, tagWitNum w 5, tagWitNum w 6]) (T := T3) hget_e3
    have heX := eraseIdx_app3_pool (coms := coms) (U := [tagWitNum w 4, tagWitNum w 5, tagWitNum w 6]) (T := T3) hget_e3 hP7
    simp only [List.length_cons, List.length_nil] at hX heX
    have hH3 : (([tagWitNum w 4, tagWitNum w 5, tagWitNum w 6] ++ P6.map coms ++ T3).eraseIdx (3 + ke3))[122]? =
        some (tagWitH w 3) := by
      rw [heX, getElem?_app3_right (by simp [hp7])]; simp [hp7]; rfl
    have hr := lookup_run (ops := ops) (ver := ver) (script := script) (dPick := 123)
      (n := n + 40)
      (pc := pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size) (pb := pb)
      (by omega) (by omega) (d := 3 + ke3)
      (by rw [hnums' 3, hd3]) hX hH3 (by rw [hH 3, ← hes' 3]; rfl)
      (by omega) (by simp [hp6, T3, witT3, MAX_STACK])
    rw [heX] at hr
    exact hr
  -- Block 7: Position 4 (`tag113Lookup 125`)
  have hb7 : Runs ops ver script (tag113Lookup 125)
      (mkSt ([tagWitNum w 4, tagWitNum w 5, tagWitNum w 6] ++ P7.map coms ++ T3)
        (n + 44) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size) pb)
      (mkSt ([tagWitNum w 5, tagWitNum w 6] ++ P8.map coms ++ T3)
        (n + 48) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
          (tag113Lookup 125).size) pb) := by
    have hd4 : nums 4 = 2 + ke4 := by simp [PQSB.tagDepth, PQSB.tagAbove] at hke4; omega
    have hX := getElem?_app3_pool (coms := coms) (U := [tagWitNum w 5, tagWitNum w 6]) (T := T3) hget_e4
    have heX := eraseIdx_app3_pool (coms := coms) (U := [tagWitNum w 5, tagWitNum w 6]) (T := T3) hget_e4 hP8
    simp only [List.length_cons, List.length_nil] at hX heX
    have hH4 : (([tagWitNum w 5, tagWitNum w 6] ++ P7.map coms ++ T3).eraseIdx (2 + ke4))[124]? =
        some (tagWitH w 4) := by
      rw [heX, getElem?_app3_right (by simp [hp8])]; simp [hp8]; rfl
    have hr := lookup_run (ops := ops) (ver := ver) (script := script) (dPick := 125)
      (n := n + 44)
      (pc := pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size)
      (pb := pb)
      (by omega) (by omega) (d := 2 + ke4)
      (by rw [hnums' 4, hd4]) hX hH4 (by rw [hH 4, ← hes' 4]; rfl)
      (by omega) (by simp [hp7, T3, witT3, MAX_STACK])
    rw [heX] at hr
    exact hr
  -- Block 8: Position 5 (`tag113Lookup 127`)
  have hb8 : Runs ops ver script (tag113Lookup 127)
      (mkSt ([tagWitNum w 5, tagWitNum w 6] ++ P8.map coms ++ T3)
        (n + 48) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
          (tag113Lookup 125).size) pb)
      (mkSt ([tagWitNum w 6] ++ P9.map coms ++ T3)
        (n + 52) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
          (tag113Lookup 125).size + (tag113Lookup 127).size) pb) := by
    have hd5 : nums 5 = 1 + ke5 := by simp [PQSB.tagDepth, PQSB.tagAbove] at hke5; omega
    have hX := getElem?_app3_pool (coms := coms) (U := [tagWitNum w 6]) (T := T3) hget_e5
    have heX := eraseIdx_app3_pool (coms := coms) (U := [tagWitNum w 6]) (T := T3) hget_e5 hP9
    simp only [List.length_cons, List.length_nil] at hX heX
    have hH5 : (([tagWitNum w 6] ++ P8.map coms ++ T3).eraseIdx (1 + ke5))[126]? =
        some (tagWitH w 5) := by
      rw [heX, getElem?_app3_right (by simp [hp9])]; simp [hp9]; rfl
    have hr := lookup_run (ops := ops) (ver := ver) (script := script) (dPick := 127)
      (n := n + 48)
      (pc := pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
        (tag113Lookup 125).size) (pb := pb)
      (by omega) (by omega) (d := 1 + ke5)
      (by rw [hnums' 5, hd5]) hX hH5 (by rw [hH 5, ← hes' 5]; rfl)
      (by omega) (by simp [hp8, T3, witT3, MAX_STACK])
    rw [heX] at hr
    exact hr
  -- Block 9: Position 6 (`tag113Lookup 129`)
  have hb9 : Runs ops ver script (tag113Lookup 129)
      (mkSt ([tagWitNum w 6] ++ P9.map coms ++ T3)
        (n + 52) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
          (tag113Lookup 125).size + (tag113Lookup 127).size) pb)
      (mkSt (P10.map coms ++ T3)
        (n + 56) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
          (tag113Lookup 125).size + (tag113Lookup 127).size + (tag113Lookup 129).size) pb) := by
    have hd6 : nums 6 = ke6 := by simp [PQSB.tagDepth, PQSB.tagAbove] at hke6; omega
    have hX := getElem?_app3_pool (coms := coms) (U := []) (T := T3) hget_e6
    have heX := eraseIdx_app3_pool (coms := coms) (U := []) (T := T3) hget_e6 hP10
    simp only [List.length_nil, Nat.zero_add, List.nil_append] at hX heX
    have hH6 : ((P9.map coms ++ T3).eraseIdx ke6)[128]? = some (tagWitH w 6) := by
      rw [heX, List.getElem?_append_right (by simp [hp10])]; simp [hp10]; rfl
    have hr := lookup_run (ops := ops) (ver := ver) (script := script) (dPick := 129)
      (n := n + 52)
      (pc := pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
        (tag113Lookup 125).size + (tag113Lookup 127).size) (pb := pb)
      (by omega) (by omega) (d := ke6)
      (by rw [hnums' 6, hd6]) hX hH6 (by rw [hH 6, ← hes' 6]; rfl)
      (by omega) (by simp [hp9, T3, witT3, MAX_STACK])
    rw [heX] at hr
    exact hr
  -- Block 10: Position 7 (`tag113FreeLookup`)
  have hb10 : Runs ops ver script tag113FreeLookup
      (mkSt (P10.map coms ++ T3)
        (n + 56) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
          (tag113Lookup 125).size + (tag113Lookup 127).size + (tag113Lookup 129).size) pb)
      (mkSt (P11.map coms ++ T4)
        (n + 61) (pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
          tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
          (tag113Lookup 125).size + (tag113Lookup 127).size + (tag113Lookup 129).size +
          tag113FreeLookup.size) pb) := by
    have hd7 : nums 7 = ke7 := by simp [PQSB.tagDepth, PQSB.tagAbove] at hke7; omega
    have hy7 : (P10.map coms ++ T3)[131]? = some (tagWitNum w 7) := by
      rw [List.getElem?_append_right (by simp [hp10])]; simp [hp10]; rfl
    have hey7 : (P10.map coms ++ T3).eraseIdx 131 = P10.map coms ++ T4 := by
      rw [List.eraseIdx_append_of_length_le (by simp [hp10])]; simp [hp10, T3, T4, witT3_to_gates]
    have hX7 : ((P10.map coms ++ T3).eraseIdx 131)[ke7]? = some (coms e7) := by
      rw [hey7]
      have h := getElem?_app3_pool (coms := coms) (U := []) (T := T4) hget_e7
      simpa using h
    have heX7 : ((P10.map coms ++ T3).eraseIdx 131).eraseIdx ke7 = P11.map coms ++ T4 := by
      rw [hey7]
      have h := eraseIdx_app3_pool (coms := coms) (U := []) (T := T4) hget_e7 hP11
      simpa using h
    have hH7 : (((P10.map coms ++ T3).eraseIdx 131).eraseIdx ke7)[131]? = some (tagWitH w 7) := by
      rw [heX7, List.getElem?_append_right (by simp [hp11])]; simp [hp11]; rfl
    have hr := freeLookup_run (ops := ops) (ver := ver) (script := script)
      (n := n + 56)
      (pc := pc + tag113Pin1.size + (tag113Lookup 115).size + (tag113Lookup 117).size +
        tag113Pin2.size + (tag113Lookup 120).size + tag113Pin3.size + (tag113Lookup 123).size +
        (tag113Lookup 125).size + (tag113Lookup 127).size + (tag113Lookup 129).size) (pb := pb)
      (d := ke7)
      hy7 (by rw [hnums' 7, hd7]) hX7 hH7 (by rw [hH 7, ← hes' 7]; rfl)
      (by omega) (by simp [hp10, T3, witT3, MAX_STACK])
    rw [heX7] at hr
    exact hr
  exact concat_pickBlocks_run hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10

end PQSB.Script
