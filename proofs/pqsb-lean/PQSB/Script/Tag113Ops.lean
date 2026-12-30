/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Workstream (a) groundwork for the 113-commitment `tags-80` lock:
* `CScriptNum` helpers (`decodeNum_size_le_four`, `decodeNum_encodeNum_int`,
  `encodeNum_size_le_four_int`) extending `PQSB.Script.Core` to signed integers;
* Single-step operational characterizations (`step_2dup_iff`, `step_3dup_iff`, `step_sub_iff`,
  `step_abs_iff`) for the four opcodes used by `tag113PickPhase` beyond `PQSB.Script.Segwit`;
* Parsing and five-phase decomposition (`parses_tag113PickPhase`, `tag113_run_phases`).
-/
module

public import PQSB.Script.Segwit
public import PQSB.Script.Tag113Bytecode

@[expose] public section

namespace PQSB.Script

/-! ### Signed `CScriptNum` helpers -/

theorem decodeNum_size_le_four {b : ByteArray} {z : ℤ} (h : decodeNum b = some z) :
    b.size ≤ 4 := by
  by_contra hgt
  have hnone := decodeNum_none_of_size (by omega : 4 < b.size)
  rw [hnone] at h
  cases h

private theorem uint8_or_0x80_ne_zero (b : UInt8) : ((b ||| 0x80) &&& 0x80) ≠ 0 := by
  have h : ∀ x : UInt8, ((x ||| 0x80) &&& 0x80) ≠ 0 := by decide
  exact h b

private theorem uint8_or_0x80_and_0x7f {b : UInt8} (h : b.toNat < 128) :
    ((b ||| 0x80) &&& 0x7f).toNat = b.toNat := by
  have hall : ∀ x : UInt8, x.toNat < 128 → ((x ||| 0x80) &&& 0x7f).toNat = x.toNat := by decide
  exact hall b h

/-- Signed round-trip for `CScriptNum`: every integer `v` with `|v| < 2^31` encodes to at most
4 bytes and decodes back to `v`. -/
theorem decodeNum_encodeNum_int {v : ℤ} (hv : v.natAbs < 2 ^ 31) :
    decodeNum (encodeNum v) = some v := by
  by_cases hnn : 0 ≤ v
  · have hv' : v = (v.toNat : ℤ) := (Int.toNat_of_nonneg hnn).symm
    rw [hv']
    exact decodeNum_encodeNum_nat (by omega)
  · have hneg : v < 0 := by omega
    have hpos : v ≠ 0 := by omega
    have hnatpos : 0 < v.natAbs := by omega
    have hne : natToLEBytes v.natAbs ≠ [] := by
      intro h0
      have := (natToLEBytes_nil_iff v.natAbs).mp h0
      omega
    have hrevne : (natToLEBytes v.natAbs).reverse ≠ [] := by simp [hne]
    obtain ⟨last, revInit, hrev⟩ := List.exists_cons_of_ne_nil hrevne
    have hbytes_eq : natToLEBytes v.natAbs = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    have hlen_le4 : (natToLEBytes v.natAbs).length ≤ 4 := by
      apply natToLEBytes_length_le_of_lt
      have : (2 : ℕ) ^ 31 < 256 ^ 4 := by norm_num
      omega
    have hdecode_orig :
        decodeNumAux revInit.reverse + last.toNat * 256 ^ revInit.length = v.natAbs := by
      have h := decodeNumAux_natToLEBytes v.natAbs
      rw [hbytes_eq, decodeNumAux_append] at h
      simp [decodeNumAux] at h
      linarith
    have hlast_high_len : (last &&& 0x80) != 0 → (natToLEBytes v.natAbs).length ≤ 3 := by
      intro hbit
      have hne0 : (last &&& 0x80) ≠ 0 := by intro h0; simp [h0] at hbit
      have hlast_ge : 128 ≤ last.toNat := by
        by_contra hlt
        exact hne0 ((uint8_and_0x80_eq_zero_iff last).mpr (by omega))
      by_contra hgt3
      have hlen4 : (natToLEBytes v.natAbs).length = 4 := by omega
      have hrev3 : revInit.length = 3 := by
        rw [hbytes_eq] at hlen4; simp at hlen4; omega
      rw [hrev3] at hdecode_orig
      have : 128 * 256 ^ 3 ≤ last.toNat * 256 ^ 3 := Nat.mul_le_mul_right _ hlast_ge
      have : (2 : ℕ) ^ 31 = 128 * 256 ^ 3 := by norm_num
      omega
    have hneg_eq : -(v.natAbs : ℤ) = v := by omega
    unfold encodeNum
    simp only [beq_iff_eq, hpos, ↓reduceIte, hrev, hneg]
    by_cases hbit : (last &&& 0x80) != 0
    · simp only [hbit, ↓reduceIte]
      have hle3 := hlast_high_len hbit
      set ba := ByteArray.mk (Array.mk (natToLEBytes v.natAbs ++ [0x80]))
      have hsz : ba.size = (natToLEBytes v.natAbs).length + 1 := by
        rw [← byteArray_data_toList_length]; simp [ba]
      have hle4' : ¬ (ba.size > 4) := by omega
      have hnz : ba.size ≠ 0 := by omega
      unfold decodeNum
      simp only [hle4', hnz, ↓reduceDIte]
      have hlast_eq : ba[ba.size - 1]'(by omega) = (0x80 : UInt8) := by
        rw [byteArray_getElem_eq_toList]
        have htl : ba.data.toList = natToLEBytes v.natAbs ++ [0x80] := rfl
        simp [htl, hsz]
      have hlow : (ba.extract 0 (ba.size - 1)).data.toList = natToLEBytes v.natAbs := by
        rw [byteArray_extract_data_toList]
        have htl : ba.data.toList = natToLEBytes v.natAbs ++ [0x80] := rfl
        simp [htl, hsz]
      rw [hlast_eq, hlow, decodeNumAux_natToLEBytes]
      simp only [show ((0x80 : UInt8) &&& 0x80 != 0) = true by decide,
        show ((0x80 : UInt8) &&& 0x7f).toNat = 0 by decide,
        ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      exact congrArg some hneg_eq
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      set ba := ByteArray.mk (Array.mk (revInit.reverse ++ [last ||| 0x80]))
      have hsz : ba.size = revInit.length + 1 := by
        rw [← byteArray_data_toList_length]; simp [ba]
      have hrev_le3 : revInit.length ≤ 3 := by
        rw [hbytes_eq] at hlen_le4; simp at hlen_le4; omega
      have hle4' : ¬ (ba.size > 4) := by omega
      have hnz : ba.size ≠ 0 := by omega
      unfold decodeNum
      simp only [hle4', hnz, ↓reduceDIte]
      have hlast_eq : ba[ba.size - 1]'(by omega) = (last ||| 0x80) := by
        rw [byteArray_getElem_eq_toList]
        have htl : ba.data.toList = revInit.reverse ++ [last ||| 0x80] := rfl
        simp [htl, hsz]
      have hlow : (ba.extract 0 (ba.size - 1)).data.toList = revInit.reverse := by
        rw [byteArray_extract_data_toList]
        have htl : ba.data.toList = revInit.reverse ++ [last ||| 0x80] := rfl
        simp [htl, hsz]
      have hlast_zero : (last &&& 0x80) = 0 := by simpa using hbit
      have hlast_lt128 : last.toNat < 128 := (uint8_and_0x80_eq_zero_iff last).mp hlast_zero
      have hmask : ((last ||| 0x80) &&& 0x7f).toNat = last.toNat :=
        uint8_or_0x80_and_0x7f hlast_lt128
      have hsign : (((last ||| 0x80) &&& 0x80) != 0) = true := by
        simp [uint8_or_0x80_ne_zero]
      have hrev_len : ba.size - 1 = revInit.length := by omega
      rw [hlast_eq, hlow, hmask, hsign, hrev_len, hdecode_orig]
      simp only [↓reduceIte]
      exact congrArg some hneg_eq

theorem encodeNum_size_le_four_int {v : ℤ} (hv : v.natAbs < 2 ^ 31) :
    (encodeNum v).size ≤ 4 :=
  decodeNum_size_le_four (decodeNum_encodeNum_int hv)

/-! ### Single-step lemmas for `OP_2DUP`, `OP_3DUP`, `OP_SUB`, `OP_ABS` -/

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

theorem step_2dup_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_2DUP) = some st' ↔
      ∃ x0 x1 R, S = x0 :: x1 :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 4 ≤ MAX_STACK ∧
        st' = mkSt (x0 :: x1 :: x0 :: x1 :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_2DUP =
      match S with
      | x0 :: x1 :: rest => some (mkSt (x0 :: x1 :: x0 :: x1 :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x0, _ | ⟨x1, R⟩⟩ <;> simp at hev
    subst hev
    exact ⟨x0, x1, R, rfl, hn, by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x0, x1, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (x0 :: x1 :: x0 :: x1 :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_3dup_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_3DUP) = some st' ↔
      ∃ x0 x1 x2 R, S = x0 :: x1 :: x2 :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 6 ≤ MAX_STACK ∧
        st' = mkSt (x0 :: x1 :: x2 :: x0 :: x1 :: x2 :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_3DUP =
      match S with
      | x0 :: x1 :: x2 :: rest =>
        some (mkSt (x0 :: x1 :: x2 :: x0 :: x1 :: x2 :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, R⟩⟩⟩ <;> simp at hev
    subst hev
    exact ⟨x0, x1, x2, R, rfl, hn,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x0, x1, x2, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (x0 :: x1 :: x2 :: x0 :: x1 :: x2 :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_sub_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_SUB) = some st' ↔
      ∃ x0 x1 R a b, S = x0 :: x1 :: R ∧ decodeNum x0 = some a ∧ decodeNum x1 = some b ∧
        n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (encodeNum (b - a) :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_SUB =
      match S with
      | x0 :: x1 :: rest => (decodeNum x0).bind fun bn2 => (decodeNum x1).bind fun bn1 =>
          some (mkSt (encodeNum (bn1 - bn2) :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x0, _ | ⟨x1, R⟩⟩
    · simp at hev
    · simp at hev
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hev
    obtain ⟨a, ha, b, hb, rfl⟩ := hev
    exact ⟨x0, x1, R, a, b, rfl, ha, hb, hn,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x0, x1, R, a, b, rfl, ha, hb, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (encodeNum (b - a) :: R) (n + 1) (pc + 1) pb, by simp [ha, hb],
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_abs_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_ABS) = some st' ↔
      ∃ x R a, S = x :: R ∧ decodeNum x = some a ∧
        n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (encodeNum (if a < 0 then -a else a) :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_ABS =
      match S with
      | x :: rest => (decodeNum x).bind fun a =>
          some (mkSt (encodeNum (if a < 0 then -a else a) :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x, R⟩
    · simp at hev
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hev
    obtain ⟨a, ha, rfl⟩ := hev
    exact ⟨x, R, a, rfl, ha, hn,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x, R, a, rfl, ha, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (encodeNum (if a < 0 then -a else a) :: R) (n + 1) (pc + 1) pb, by simp [ha],
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

/-! ### Parsing and five-phase decomposition of `tag113Script` -/

theorem parses_tag113Pin1 : Parses tag113Pin1 := by
  unfold tag113Pin1
  exact (((((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append
    (parses_ops [OP_ROLL, OP_3DUP, OP_SUB, OP_SUB, OP_ROLL] (by decide))).append
    (parses_num (by omega))).append
    (parses_ops [OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY] (by decide))

theorem parses_tag113Pin2 : Parses tag113Pin2 := by
  unfold tag113Pin2
  exact (((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append
    (parses_ops [OP_ROLL, OP_2DUP, OP_SUB, OP_ABS, OP_ROLL] (by decide))).append
    (parses_num (by omega))).append
    (parses_ops [OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY] (by decide))

theorem parses_tag113Pin3 : Parses tag113Pin3 := by
  unfold tag113Pin3
  exact (((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append
    (parses_ops [OP_ROLL, OP_2DUP, OP_SUB, OP_ABS, OP_ROLL] (by decide))).append
    (parses_num (by omega))).append
    (parses_ops [OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY] (by decide))

theorem parses_tag113Lookup {d : ℕ} (hd : d < 2 ^ 31) : Parses (tag113Lookup d) := by
  unfold tag113Lookup
  exact ((parses_ops [OP_ROLL] (by decide)).append (parses_num hd)).append
    (parses_ops [OP_PICK, OP_HASH160, OP_EQUALVERIFY] (by decide))

theorem parses_tag113FreeLookup : Parses tag113FreeLookup := by
  unfold tag113FreeLookup
  exact (((parses_num (by omega)).append (parses_ops [OP_ROLL, OP_ROLL] (by decide))).append
    (parses_num (by omega))).append
    (parses_ops [OP_PICK, OP_HASH160, OP_EQUALVERIFY] (by decide))

theorem parses_tag113PickPhase : Parses tag113PickPhase := by
  unfold tag113PickPhase
  apply parses_concatBytes
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- Five-phase decomposition of `tag113Script`: commitment pushes, 11-step pick phase,
51 `OP_2DROP`s, 8 ECDSA gate blocks, and final `<pub> OP_CHECKSIG`. -/
theorem tag113_run_phases {coms : Fin 113 → ByteArray} {pub : ByteArray} {limits : Fin 8 → ℕ}
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) {st0 st : ExecState} :
    Runs ops ver script (tag113Script coms pub limits) st0 st ↔
      ∃ st1 st2 st3 st4,
        Runs ops ver script (segwitPushComs coms) st0 st1 ∧
        Runs ops ver script tag113PickPhase st1 st2 ∧
        Runs ops ver script (segwitDropPool 102) st2 st3 ∧
        Runs ops ver script (segwitGatesFrom limits 0) st3 st4 ∧
        Runs ops ver script (segwitOrdTail pub) st4 st := by
  have h1 := parses_pushComs hcoms
  have h2 := parses_tag113PickPhase
  have h3 : Parses (segwitDropPool 102) := ⟨_, parse_dropPool 102⟩
  have h4 := parses_gatesFrom hlim
  have h5 := parses_ordTail hpub
  unfold tag113Script tag113Prefix
  rw [Runs.append_iff (((h1.append h2).append h3).append h4) h5]
  constructor
  · rintro ⟨st4, h, hE⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4] at h
    obtain ⟨st3, h, hD⟩ := h
    rw [Runs.append_iff (h1.append h2) h3] at h
    obtain ⟨st2, h, hC⟩ := h
    rw [Runs.append_iff h1 h2] at h
    obtain ⟨st1, hA, hB⟩ := h
    exact ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩
  · rintro ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩
    refine ⟨st4, ?_, hE⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4]
    refine ⟨st3, ?_, hD⟩
    rw [Runs.append_iff (h1.append h2) h3]
    refine ⟨st2, ?_, hC⟩
    rw [Runs.append_iff h1 h2]
    exact ⟨st1, hA, hB⟩

end PQSB.Script
