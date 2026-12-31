/-
Exact templates for src/tags_h256.rs. The byte arrays below are fixtures
extracted from Rust. The independent Lean emitter shares the star-gate geometry
with Tag87Bytecode. No script bytes are rewritten in place.
-/
module

public import PQSB.Script.Tag87Bytecode
public import ScriptConformance.Hash
-- Kernel reduction of the conformance hasher needs the bodies of its loops and byte operations.
import all ScriptConformance.Hash
import all ScriptConformance.Hex
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Basic

@[expose] public section

namespace PQSB.Script

/-- Production `tags-87-h256` window profile `[58, 59, 59, 59, 59, 59, 58, 59, 58]`
(balanced `3×58` at gates 0, 6, 8: lifts unconditional all-18-key security to `86.8436 b` while
preserving exact Dual-52 `D_6 = 244 B / D_9 = 180 B` and zero RIPEMD-160). -/
def tag87H256D : Fin 9 → ℕ := fun i =>
  match i.val with
  | 0 | 6 | 8 => 58
  | _ => 59

end PQSB.Script

namespace PQSB.Script.TagsH256Certificates

/-! A successful audit entails a successful parse. Only instruction boundaries
are inspected. A clean suffix state permits sound composition of op counts even
when the next fragment starts with CHECKMULTISIG. -/

def cleanItem (i : ScriptItem) : Bool :=
  i.opcode != OP_HASH160 && i.opcode != OP_RIPEMD160

def audit (s : ByteArray) : Option (ℕ × Bool × Option ℕ) :=
  (parseScript s).map fun xs => (countOpsItemsAux xs none, xs.all cleanItem, lastSmallAfter xs none)

abbrev Certified (s : ByteArray) (n : ℕ) : Prop := audit s = some (n, true, none)

theorem Certified.spec {s : ByteArray} {n : ℕ} (h : Certified s n) :
    countOpsScript s = some n ∧
    ∃ xs, parseScript s = some xs ∧ ∀ i ∈ xs, i.opcode ≠ OP_HASH160 ∧ i.opcode ≠ OP_RIPEMD160 := by
  unfold Certified audit at h
  cases hp : parseScript s with
  | none => simp [hp] at h
  | some xs =>
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    refine ⟨by simp [countOpsScript, hp, h.1], xs, rfl, ?_⟩
    simpa [List.all_eq_true, cleanItem] using h.2.1

theorem Certified.append {a b : ByteArray} {m n : ℕ}
    (ha : Certified a m) (hb : Certified b n) : Certified (a ++ b) (m + n) := by
  unfold Certified audit at *
  cases pa : parseScript a with
  | none => simp [pa] at ha
  | some xs =>
    cases pb : parseScript b with
    | none => simp [pb] at hb
    | some ys =>
      simp only [pa, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
      simp only [pb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      rw [parseScript_append pa pb, Option.map_some]
      simp only [countOpsItemsAux_append, lastSmallAfter_append, List.all_append,
        ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, Bool.and_self]

theorem certifiedPush {b : ByteArray} (h : b.size ≤ MAX_PUSH) : Certified (encodePush b) 0 := by
  obtain ⟨op, hop, hp⟩ := parseScript_encodePush h
  have clean : ∀ x : UInt8, x ≤ 0x4e → (x != OP_HASH160 && x != OP_RIPEMD160) = true := by decide
  unfold Certified audit
  rw [hp, Option.map_some]
  simp only [countOpsItemsAux, lastSmallAfter, List.all_cons, List.all_nil, cleanItem,
    clean op hop, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem certifiedPushes {bs : List ByteArray} (h : ∀ b ∈ bs, b.size ≤ MAX_PUSH) :
    Certified (concatBytes (bs.map encodePush)) 0 := by
  induction bs with
  | nil => decide +kernel
  | cons b bs ih =>
    rw [List.map_cons, concatBytes_cons]
    exact (certifiedPush (h b (by simp))).append (ih fun c hc => h c (by simp [hc]))

theorem certifiedOwner {pub : ByteArray} (h : pub.size = 33) :
    Certified (starOwnerPrefix pub) 1 :=
  (certifiedPush (b := pub) (by rw [h]; decide)).append
    (show Certified (ByteArray.mk #[OP_CHECKSIGVERIFY]) 1 by decide +kernel)

/-! The first pool height is parameterized (`N = 84` for `tags-79-h256-turbo` and
`tags-87-h256`). Each pick depth is the current pool height plus a fixed offset
from the symbolic witness layout. -/

def roll (d : ℕ) : ByteArray := encodeSmallInt d ++ ByteArray.mk #[OP_ROLL]

def opening (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ encodeSmallInt d ++ ByteArray.mk #[OP_PICK, OP_HASH256, OP_EQUALVERIFY]

def tag (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ roll d ++ ByteArray.mk #[OP_SHA256, OP_EQUALVERIFY]

def pick9 (n : ℕ) : ByteArray :=
  concatBytes [
    roll n, roll (n+1), ByteArray.mk #[OP_2DUP], opening (n+41), opening (n+38),
    ByteArray.mk #[OP_SUB, OP_ABS],
    roll (n-1), roll n, roll (n+1), ByteArray.mk #[OP_3DUP],
    opening (n+42), opening (n+39), opening (n+36), ByteArray.mk #[OP_SUB, OP_ABS], tag (n+6),
    roll (n-4), roll (n-3), roll (n-2), ByteArray.mk #[OP_3DUP],
    opening (n+41), opening (n+37), opening (n+32), tag (n+1), ByteArray.mk #[OP_SUB, OP_ABS],
    roll (n-7), opening (n+33), tag (n-4), tag (n-6), tag (n-8)]

/-- Rust emits the odd DROP *before* any 2DROPs. -/
def drops (n : ℕ) : ByteArray :=
  ByteArray.mk (Array.replicate (n % 2) OP_DROP ++ Array.replicate (n / 2) OP_2DROP)

/-- From the first star through the hub. -/
def nineStars (d : Fin 9 → ℕ) : ByteArray :=
  starGate (tag87GateSigmaFirst d 0) (tag87GateDepthSigma d 0)
      (tag87GateDepthT d 0) (tag87GateDepthA d 0) ++
    ByteArray.mk #[OP_CODESEPARATOR] ++ tag87GatesFrom d 1 ++ tag87HubBody

def body9 (n : ℕ) (d : Fin 9 → ℕ) : ByteArray :=
  pick9 n ++ drops (n - 14 - tag87GatePool d 0) ++ nineStars d

/-! Production and test vectors from `tags_h256::build_script`,
excluding owner, reverse-order pushes, and final truthy push. -/

def tags87H256BodyExpected : ByteArray := ByteArray.mk #[
  0x01, 0x54, 0x7a, 0x01, 0x55, 0x7a, 0x6e, 0x7a, 0x01, 0x7d, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7a,
  0x79, 0xaa, 0x88, 0x94, 0x90, 0x01, 0x53, 0x7a, 0x01, 0x54, 0x7a, 0x01, 0x55, 0x7a, 0x6f, 0x7a,
  0x01, 0x7e, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7b, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x78, 0x79, 0xaa,
  0x88, 0x94, 0x90, 0x7a, 0x01, 0x5a, 0x7a, 0xa8, 0x88, 0x01, 0x50, 0x7a, 0x01, 0x51, 0x7a, 0x01,
  0x52, 0x7a, 0x6f, 0x7a, 0x01, 0x7d, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x79, 0x79, 0xaa, 0x88, 0x7a,
  0x01, 0x74, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x55, 0x7a, 0xa8, 0x88, 0x94, 0x90, 0x01, 0x4d, 0x7a,
  0x7a, 0x01, 0x75, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x50, 0x7a, 0xa8, 0x88, 0x7a, 0x01, 0x4e, 0x7a,
  0xa8, 0x88, 0x7a, 0x01, 0x4c, 0x7a, 0xa8, 0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x01, 0x48, 0x79, 0x82, 0x79, 0xad, 0x01, 0x49, 0x79, 0x01, 0x39, 0x79, 0xad,
  0xab, 0x01, 0x47, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x38, 0x79, 0xad, 0xab, 0x6d,
  0x01, 0x49, 0x79, 0x01, 0x45, 0x79, 0x82, 0x79, 0xad, 0x01, 0x35, 0x79, 0xad, 0xab, 0x01, 0x43,
  0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x34, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x49, 0x79,
  0x01, 0x41, 0x79, 0x82, 0x79, 0xad, 0x01, 0x31, 0x79, 0xad, 0xab, 0x01, 0x3f, 0x79, 0x82, 0x79,
  0xad, 0x01, 0x4a, 0x79, 0x01, 0x30, 0x79, 0xad, 0xab, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x01, 0x39, 0x79, 0x01, 0x2b, 0x79, 0x82, 0x79, 0xad, 0x01, 0x1b, 0x79, 0xad,
  0xab, 0x01, 0x29, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x1a, 0x79, 0xad, 0xab, 0x6d,
  0x6d, 0x01, 0x39, 0x79, 0x01, 0x25, 0x79, 0x82, 0x79, 0xad, 0x01, 0x15, 0x79, 0xad, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0xab, 0x5f, 0xaf, 0xad, 0xad, 0xad
]

theorem tags87H256Body_eq : body9 84 tag87H256D = tags87H256BodyExpected := by decide +kernel

theorem tags87H256Body_audit :
    (body9 84 tag87H256D).size = 286 ∧ Certified (body9 84 tag87H256D) 200 := by
  rw [tags87H256Body_eq]
  decide +kernel

def tags87H256TestBodyExpected : ByteArray := ByteArray.mk #[
  0x01, 0x54, 0x7a, 0x01, 0x55, 0x7a, 0x6e, 0x7a, 0x01, 0x7d, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7a,
  0x79, 0xaa, 0x88, 0x94, 0x90, 0x01, 0x53, 0x7a, 0x01, 0x54, 0x7a, 0x01, 0x55, 0x7a, 0x6f, 0x7a,
  0x01, 0x7e, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7b, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x78, 0x79, 0xaa,
  0x88, 0x94, 0x90, 0x7a, 0x01, 0x5a, 0x7a, 0xa8, 0x88, 0x01, 0x50, 0x7a, 0x01, 0x51, 0x7a, 0x01,
  0x52, 0x7a, 0x6f, 0x7a, 0x01, 0x7d, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x79, 0x79, 0xaa, 0x88, 0x7a,
  0x01, 0x74, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x55, 0x7a, 0xa8, 0x88, 0x94, 0x90, 0x01, 0x4d, 0x7a,
  0x7a, 0x01, 0x75, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x50, 0x7a, 0xa8, 0x88, 0x7a, 0x01, 0x4e, 0x7a,
  0xa8, 0x88, 0x7a, 0x01, 0x4c, 0x7a, 0xa8, 0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x01, 0x48, 0x79, 0x82, 0x79, 0xad, 0x01, 0x49, 0x79, 0x01, 0x39, 0x79, 0xad,
  0xab, 0x01, 0x47, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x38, 0x79, 0xad, 0xab, 0x6d,
  0x01, 0x49, 0x79, 0x01, 0x45, 0x79, 0x82, 0x79, 0xad, 0x01, 0x35, 0x79, 0xad, 0xab, 0x01, 0x43,
  0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x34, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x49, 0x79,
  0x01, 0x41, 0x79, 0x82, 0x79, 0xad, 0x01, 0x31, 0x79, 0xad, 0xab, 0x01, 0x3f, 0x79, 0x82, 0x79,
  0xad, 0x01, 0x4a, 0x79, 0x01, 0x30, 0x79, 0xad, 0xab, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x01, 0x2c, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x1d, 0x79, 0xad, 0xab,
  0x6d, 0x01, 0x29, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x1a, 0x79, 0xad, 0xab, 0x6d,
  0x01, 0x26, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x17, 0x79, 0xad, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0xab, 0x5f, 0xaf, 0xad, 0xad, 0xad
]

theorem tags87H256TestBody_eq : body9 84 tag87DTest = tags87H256TestBodyExpected := by decide +kernel

theorem tags87H256TestBody_audit :
    (body9 84 tag87DTest).size = 286 ∧ Certified (body9 84 tag87DTest) 200 := by
  rw [tags87H256TestBody_eq]
  decide +kernel

/-! Full templates. Pad is the final payload after the seed hash and truthiness
adjustment, exactly as in the older certificate interfaces. -/

def script {N : ℕ} (cs : Fin N → ByteArray) (pub body pad : ByteArray) : ByteArray :=
  starOwnerPrefix pub ++ segwitPushComs cs ++ body ++ encodePush pad

def wire {N : ℕ} (cs : Fin N → ByteArray) (pub expected pad : ByteArray) : List UInt8 :=
  (0x21 :: pub.data.toList ++ [OP_CHECKSIGVERIFY]) ++
    ((List.finRange N).reverse.map fun j => 0x20 :: (cs j).data.toList).flatten ++
    expected.data.toList ++ (UInt8.ofNat pad.size :: pad.data.toList)

theorem smallPush {b : ByteArray} (h₀ : 0 < b.size) (h : b.size ≤ 75) :
    (encodePush b).data.toList = UInt8.ofNat b.size :: b.data.toList ∧
    (encodePush b).size = 1 + b.size := by
  have he : encodePush b = ByteArray.mk #[UInt8.ofNat b.size] ++ b := by
    simp [encodePush, Nat.ne_of_gt h₀, h]
  rw [he, ByteArray.data_append, Array.toList_append, ByteArray.size_append]
  exact ⟨rfl, rfl⟩

private theorem flattenBytes (xs : List ByteArray) :
    (concatBytes xs).data.toList = (xs.map fun b => b.data.toList).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [concatBytes_cons, ByteArray.data_append, Array.toList_append, ih]; rfl

theorem poolSize {N : ℕ} {cs : Fin N → ByteArray} (hc : ∀ j, (cs j).size = 32) :
    (segwitPushComs cs).size = N * 33 := by
  unfold segwitPushComs
  rw [concatBytes_size_sum, List.map_map]
  have h : ((List.finRange N).reverse.map (ByteArray.size ∘ fun j => encodePush (cs j))) =
      List.replicate N 33 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    simpa [hc j] using (smallPush (b := cs j) (by rw [hc]; decide) (by rw [hc]; decide)).2
  rw [h, List.sum_replicate, smul_eq_mul]

theorem certifiedPool {N : ℕ} {cs : Fin N → ByteArray} (hc : ∀ j, (cs j).size = 32) :
    Certified (segwitPushComs cs) 0 := by
  rw [segwitPushComs_eq]
  apply certifiedPushes
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  rw [hc]; decide

theorem script_certificate {N bytes ops : ℕ} {cs : Fin N → ByteArray} {pub body expected pad : ByteArray}
    (hc : ∀ j, (cs j).size = 32) (hp : pub.size = 33) (hpad : 0 < pad.size ∧ pad.size ≤ 75)
    (he : body = expected) (ha : body.size = bytes ∧ Certified body ops) :
    (script cs pub body pad).data.toList = wire cs pub expected pad ∧
    (script cs pub body pad).size = 35 + N * 33 + bytes + (1 + pad.size) ∧
    Certified (script cs pub body pad) (1 + ops) := by
  have hpool : (segwitPushComs cs).data.toList =
      ((List.finRange N).reverse.map fun j => 0x20 :: (cs j).data.toList).flatten := by
    unfold segwitPushComs
    rw [flattenBytes, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simpa [hc j] using (smallPush (b := cs j) (by rw [hc]; decide) (by rw [hc]; decide)).1
  have hcp := certifiedPool hc
  obtain ⟨padData, padLen⟩ := smallPush hpad.1 hpad.2
  refine ⟨?_, ?_, ((certifiedOwner hp).append hcp |>.append ha.2).append
    (certifiedPush (b := pad) (by unfold MAX_PUSH; omega))⟩
  · have hpub := (smallPush (b := pub) (by omega) (by omega)).1
    rw [hp] at hpub
    unfold script wire starOwnerPrefix
    simp only [ByteArray.data_append, Array.toList_append, hpub, hpool, he, padData]
    rfl
  · unfold script
    simp only [ByteArray.size_append, starOwnerPrefix_size hp, poolSize hc, ha.1, padLen]

theorem tags87H256_script (test : Bool) {cs : Fin 84 → ByteArray} {pub pad : ByteArray}
    (hc : ∀ j, (cs j).size = 32) (hp : pub.size = 33) (ht : pad.size = 17) :
    let b := body9 84 (if test then tag87DTest else tag87H256D)
    let expected := if test then tags87H256TestBodyExpected else tags87H256BodyExpected
    (script cs pub b pad).data.toList = wire cs pub expected pad ∧
      (script cs pub b pad).size = 3111 ∧ Certified (script cs pub b pad) 201 := by
  have hpad : 0 < pad.size ∧ pad.size ≤ 75 := by omega
  cases test
  · simpa only [ht, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul] using script_certificate hc hp hpad tags87H256Body_eq tags87H256Body_audit
  · simpa only [ht, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul] using script_certificate hc hp hpad tags87H256TestBody_eq tags87H256TestBody_audit

/-! Opcode exclusion also holds outside the fixed certificate layouts.
Custom windows are bytes. No size, valid depth, or budget conclusion is
inferred for a custom layout. -/

abbrev NoRipemd (s : ByteArray) : Prop :=
  (parseScript s).map (fun xs => xs.all cleanItem) = some true

theorem Certified.noRipemd {s : ByteArray} {n : ℕ} (h : Certified s n) : NoRipemd s := by
  obtain ⟨xs, hp, hall⟩ := h.spec.2
  simpa [NoRipemd, hp, List.all_eq_true, cleanItem] using hall

theorem NoRipemd.append {a b : ByteArray} (ha : NoRipemd a) (hb : NoRipemd b) :
    NoRipemd (a ++ b) := by
  unfold NoRipemd at *
  obtain ⟨xs, hx, he⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨ys, hy, hf⟩ := Option.map_eq_some_iff.mp hb
  rw [parseScript_append hx hy, Option.map_some, List.all_append, he, hf]
  rfl

private theorem clean_concat {α : Type} (is : List α) {f : α → ByteArray}
    (h : ∀ i, NoRipemd (f i)) : NoRipemd (concatBytes (is.map f)) := by
  induction is with
  | nil => exact (show NoRipemd ByteArray.empty by decide +kernel)
  | cons i is ih =>
    rw [List.map_cons, concatBytes_cons]
    exact (h i).append ih

private theorem clean_num {d : ℕ} (hd : d < 2^31) : NoRipemd (encodeSmallInt d) := by
  obtain ⟨i, hp, -, hi, -⟩ := parseScript_encodeSmallInt hd
  have h : ∀ x : UInt8, x ≤ 0x60 → (x != OP_HASH160 && x != OP_RIPEMD160) = true := by decide
  unfold NoRipemd
  rw [hp, Option.map_some, List.all_cons, List.all_nil, Bool.and_true, cleanItem, h _ hi]

private theorem clean_gate {b : Bool} {s t a : ℕ}
    (hs : s < 2^31) (ht : t < 2^31) (ha : a < 2^31) :
    NoRipemd (starGate b s t a) := by
  have hp : NoRipemd (ByteArray.mk #[OP_PICK]) := by decide +kernel
  have hc : NoRipemd (ByteArray.mk #[OP_PICK, OP_CHECKSIGVERIFY]) := by decide +kernel
  have hsize : NoRipemd (starSizePickCheck t) :=
    (clean_num ht).append (show NoRipemd (ByteArray.mk #[OP_PICK, OP_SIZE, OP_PICK, OP_CHECKSIGVERIFY])
      by decide +kernel)
  cases b
  · exact (((hsize.append (clean_num hs)).append hp).append (clean_num ha)).append hc
  · exact ((((clean_num hs).append hp).append hsize).append (clean_num ha)).append hc

private theorem clean_drops {s : ByteArray} {xs : List UInt8}
    (he : s = ByteArray.mk xs.toArray) (h : ∀ op ∈ xs, op = OP_DROP ∨ op = OP_2DROP) :
    NoRipemd s := by
  have hp : ∀ op ∈ xs, 0x4f ≤ op := by
    intro op ho
    rcases h op ho with rfl | rfl <;> decide
  unfold NoRipemd
  rw [he, parse_ops xs hp, Option.map_some, Option.some.injEq, List.all_eq_true]
  intro i hi
  obtain ⟨op, ho, rfl⟩ := List.mem_map.mp hi
  rcases h op ho with rfl | rfl <;> decide

private theorem clean_dropPool (n : ℕ) : NoRipemd (segwitDropPool n) := by
  apply clean_drops (segwitDropPool_eq n)
  intro op ho
  rcases List.mem_append.mp ho with h | h <;> rw [List.eq_of_mem_replicate h] <;> simp

private theorem clean_firstDrops (n : ℕ) : NoRipemd (drops n) := by
  apply clean_drops (xs := List.replicate (n % 2) OP_DROP ++ List.replicate (n / 2) OP_2DROP)
  · unfold drops
    congr 1
    simp
  intro op ho
  rcases List.mem_append.mp ho with h | h <;> rw [List.eq_of_mem_replicate h] <;> simp

private theorem clean_sep : NoRipemd (ByteArray.mk #[OP_CODESEPARATOR]) := by decide +kernel

/-- Single-sig 9-gate `N = 84` schedule, for any byte-valued limits. -/
theorem body9_noRipemd {d : Fin 9 → ℕ} (hd : ∀ i, d i ≤ 255) :
    NoRipemd (body9 84 d) := by
  have h₀ : NoRipemd (pick9 84) := by decide +kernel
  have hgate (i : Fin 9) : NoRipemd (starGate (tag87GateSigmaFirst d i) (tag87GateDepthSigma d i)
      (tag87GateDepthT d i) (tag87GateDepthA d i)) := by
    have hp := (show ∀ j, tag87PosB j ≤ 28 by decide) i
    have h := hd i
    apply clean_gate <;> simp only [tag87GateDepthSigma, tag87GateDepthT, tag87GateDepthA,
      tag87GatePool, tag87GateRaw] <;> (try split_ifs) <;> omega
  have hrest : NoRipemd (tag87GatesFrom d 1) := by
    unfold tag87GatesFrom tag87GatesRange
    apply clean_concat
    intro i
    have hc := (clean_dropPool (2 * tag87GateDrops d i)).append (hgate i)
    unfold tag87GateSegment
    split_ifs
    · exact hc.append clean_sep
    · exact (hc.append (clean_dropPool _)).append clean_sep
  have hs : NoRipemd (nineStars d) := (((hgate 0).append clean_sep).append hrest).append
    (show NoRipemd tag87HubBody by decide +kernel)
  exact (h₀.append (clean_firstDrops _)).append hs

/-- The one-byte Rust tail uses OP_1. Longer tails are data pushes. -/
inductive Tail where
  | one
  | payload (b : ByteArray) (hb : b.size ≤ 75)

def Tail.bytes : Tail → ByteArray
  | .one => ByteArray.mk #[OP_1]
  | .payload b _ => encodePush b

theorem Tail.noRipemd (t : Tail) : NoRipemd t.bytes := by
  cases t with
  | one => decide +kernel
  | payload b hb => exact (certifiedPush (le_trans hb (by decide : 75 ≤ MAX_PUSH))).noRipemd

theorem custom_script_noRipemd {N : ℕ} {cs : Fin N → ByteArray} {pub b : ByteArray}
    (hc : ∀ j, (cs j).size = 32) (hp : pub.size = 33) (hb : NoRipemd b) (t : Tail) :
    NoRipemd (starOwnerPrefix pub ++ segwitPushComs cs ++ b ++ t.bytes) := by
  exact (((certifiedOwner hp).append (certifiedPool hc)).noRipemd.append hb).append t.noRipemd

/-- Length of the BIP-143 preimage after the k-th separator, for an 18-byte
serialized tail. Locate separators on instruction boundaries, including when
a pushed number happens to equal an opcode. Reject a missing separator or a
suffix too long for a one-byte CompactSize. -/
def preimageLength (body : ByteArray) (k : ℕ) : Option ℕ := do
  let items ← parseScript body
  let (remaining, bytes) := items.foldl (fun (p : ℕ × ℕ) i =>
    if p.1 = 0 then (0, p.2 + i.rawLen)
    else if i.opcode = OP_CODESEPARATOR then (p.1 - 1, 0) else p) (k, 0)
  guard (remaining = 0 ∧ bytes + 18 < 253)
  return 156 + 1 + (bytes + 18)

def DualAligned (body : ByteArray) : Prop :=
  preimageLength body 6 = some 244 ∧ preimageLength body 9 = some 180 ∧
  244 % 64 = 52 ∧ 180 % 64 = 52

theorem tags87H256Body_dualAligned : DualAligned (body9 84 tag87H256D) := by
  rw [tags87H256Body_eq]
  unfold DualAligned
  decide +kernel

end PQSB.Script.TagsH256Certificates
