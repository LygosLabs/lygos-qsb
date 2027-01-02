/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Exact byte-for-byte templates, consensus op-count (`201 ≤ 201`), script-size (`3,345 B ≤ 3,600 B`),
zero-160-bit-hash (`OP_SHA1` / `OP_RIPEMD160` / `OP_HASH160` exclusion on instruction boundaries),
and Dual-52 (`D_6 = 244 B / D_9 = 180 B`, `% 64 = 52`) certificates for `src/tags_h256.rs`
(`N = 91, g = 4, H = 9, m = 5`, `v0.5.0`):

* `tags-79-h256-turbo` (`W1a`, `D = [58, 59×5, 58, 59×2]`)
* `tags-85-h256` (`W2-Opt9`, `D = [58, 59×5, 58, 59, 58]`)
* `tags-87-h256` (`W1a`, `D = [58, 59×5, 58, 59, 58]`)
* Test-length `W1a` and `W2-Opt9` (`D = [58, 59×8]`).
-/
module

public import PQSB.Script.TagH256Bytecode

@[expose] public section

namespace PQSB.Script.TagsH256Certificates

/-! ### Instruction-boundary opcode audit (zero `OP_SHA1`, `OP_RIPEMD160`, `OP_HASH160`) -/

def cleanItem (i : ScriptItem) : Bool :=
  i.opcode != OP_HASH160 && i.opcode != OP_RIPEMD160 && i.opcode != OP_SHA1

def audit (s : ByteArray) : Option (ℕ × Bool × Option ℕ) :=
  (parseScript s).map fun xs => (countOpsItemsAux xs none, xs.all cleanItem, lastSmallAfter xs none)

abbrev Certified (s : ByteArray) (n : ℕ) : Prop := audit s = some (n, true, none)

theorem Certified.spec {s : ByteArray} {n : ℕ} (h : Certified s n) :
    countOpsScript s = some n ∧
    ∃ xs, parseScript s = some xs ∧
      ∀ i ∈ xs, i.opcode ≠ OP_HASH160 ∧ i.opcode ≠ OP_RIPEMD160 ∧ i.opcode ≠ OP_SHA1 := by
  unfold Certified audit at h
  cases hp : parseScript s with
  | none => simp [hp] at h
  | some xs =>
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    refine ⟨by simp [countOpsScript, hp, h.1], xs, rfl, ?_⟩
    intro i hi
    have hci : cleanItem i = true := List.all_eq_true.mp h.2.1 i hi
    simp only [cleanItem, Bool.and_eq_true, bne_iff_ne] at hci
    exact ⟨hci.1.1, hci.1.2, hci.2⟩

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
  have clean : ∀ x : UInt8, x ≤ 0x4e →
      (x != OP_HASH160 && x != OP_RIPEMD160 && x != OP_SHA1) = true := by decide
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

/-! ### Independent parameterized `pick9` / `body9` emitter (`N = 91`, `W1a` & `W2-Opt9`) -/

def roll (d : ℕ) : ByteArray := encodeSmallInt d ++ ByteArray.mk #[OP_ROLL]

def opening (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ encodeSmallInt d ++ ByteArray.mk #[OP_PICK, OP_HASH256, OP_EQUALVERIFY]

def tag (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ roll d ++ ByteArray.mk #[OP_SHA256, OP_EQUALVERIFY]

def pick9 (sched : PQSB.TagH256Schedule) (n : ℕ) : ByteArray :=
  match sched with
  | .w1a =>
    concatBytes [
      roll n, roll (n + 1), ByteArray.mk #[OP_2DUP], opening (n + 40), opening (n + 37),
      ByteArray.mk #[OP_SUB, OP_ABS],
      roll (n - 1), roll n, roll (n + 1), ByteArray.mk #[OP_3DUP],
      opening (n + 41), opening (n + 38), opening (n + 35), tag (n + 7),
      ByteArray.mk #[OP_SUB, OP_ABS],
      roll (n - 4), roll (n - 3), roll (n - 2), ByteArray.mk #[OP_3DUP],
      opening (n + 40), opening (n + 36), opening (n + 31),
      ByteArray.mk #[OP_SUB, OP_SUB], tag (n - 1),
      roll (n - 8), opening (n + 31), tag (n - 5), tag (n - 7)]
  | .w2Opt9 =>
    concatBytes [
      roll n, opening (n + 37),
      roll (n - 1), roll n, ByteArray.mk #[OP_2DUP], opening (n + 39), opening (n + 36),
      ByteArray.mk #[OP_SUB, OP_ABS],
      roll (n - 2), roll (n - 1), roll n, ByteArray.mk #[OP_3DUP],
      opening (n + 40), opening (n + 37), opening (n + 34), tag (n + 5),
      ByteArray.mk #[OP_SUB, OP_ABS],
      roll (n - 5), roll (n - 4), ByteArray.mk #[OP_2DUP], opening (n + 37), opening (n + 33),
      ByteArray.mk #[OP_SUB, OP_ABS],
      roll (n - 6), opening (n + 34), tag (n - 3), tag (n - 5), tag (n - 7)]

/-- Rust emits the odd DROP *before* any 2DROPs. -/
def drops (n : ℕ) : ByteArray :=
  ByteArray.mk (Array.replicate (n % 2) OP_DROP ++ Array.replicate (n / 2) OP_2DROP)

/-- From the first star gate through the hub. -/
def nineStars (d : Fin 9 → ℕ) : ByteArray :=
  starGate (tagH256GateSigmaFirst d 0) (tagH256GateDepthSigma d 0)
      (tagH256GateDepthT d 0) (tagH256GateDepthA d 0) ++
    ByteArray.mk #[OP_CODESEPARATOR] ++ tagH256GatesFrom d 1 ++ tagH256HubBody

def body9 (sched : PQSB.TagH256Schedule) (n : ℕ) (d : Fin 9 → ℕ) : ByteArray :=
  pick9 sched n ++ drops (n - 13 - tagH256GatePool d 0) ++ nineStars d

theorem tagH256PickPhase_eq_pick9 (sched : PQSB.TagH256Schedule) :
    tagH256PickPhase sched = pick9 sched 91 := by
  cases sched <;> decide +kernel

/-! ### Exact 289-byte body fixtures (copied verbatim from `src/proven.rs`) -/

/-- Exact 289-byte constant body of `tags-87-h256` (`W1a`, `N = 91`, `D = [58, 59×5, 58, 59, 58]`,
SHA-256 `bfbfd78c11e7979dd07869e22f4768e6ca21ff01de5112dd18577962cf012ac2`). -/
def tags87H256BodyExpected : ByteArray := ByteArray.mk #[
  0x01, 0x5b, 0x7a, 0x01, 0x5c, 0x7a, 0x6e, 0x7a, 0x02, 0x83, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x02,
  0x80, 0x00, 0x79, 0xaa, 0x88, 0x94, 0x90, 0x01, 0x5a, 0x7a, 0x01, 0x5b, 0x7a, 0x01, 0x5c, 0x7a,
  0x6f, 0x7a, 0x02, 0x84, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x02, 0x81, 0x00, 0x79, 0xaa, 0x88, 0x7a,
  0x01, 0x7e, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x62, 0x7a, 0xa8, 0x88, 0x94, 0x90, 0x01, 0x57, 0x7a,
  0x01, 0x58, 0x7a, 0x01, 0x59, 0x7a, 0x6f, 0x7a, 0x02, 0x83, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x01,
  0x7f, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7a, 0x79, 0xaa, 0x88, 0x94, 0x94, 0x7a, 0x01, 0x5a, 0x7a,
  0xa8, 0x88, 0x01, 0x53, 0x7a, 0x7a, 0x01, 0x7a, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x56, 0x7a, 0xa8,
  0x88, 0x7a, 0x01, 0x54, 0x7a, 0xa8, 0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x48, 0x79, 0x82, 0x79, 0xad, 0x01, 0x49, 0x79, 0x01,
  0x39, 0x79, 0xad, 0xab, 0x01, 0x47, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x38, 0x79,
  0xad, 0xab, 0x6d, 0x01, 0x49, 0x79, 0x01, 0x45, 0x79, 0x82, 0x79, 0xad, 0x01, 0x35, 0x79, 0xad,
  0xab, 0x01, 0x43, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x34, 0x79, 0xad, 0xab, 0x6d,
  0x01, 0x49, 0x79, 0x01, 0x41, 0x79, 0x82, 0x79, 0xad, 0x01, 0x31, 0x79, 0xad, 0xab, 0x01, 0x3f,
  0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x30, 0x79, 0xad, 0xab, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x39, 0x79, 0x01, 0x2b, 0x79, 0x82, 0x79, 0xad, 0x01,
  0x1b, 0x79, 0xad, 0xab, 0x01, 0x29, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x1a, 0x79,
  0xad, 0xab, 0x6d, 0x6d, 0x01, 0x39, 0x79, 0x01, 0x25, 0x79, 0x82, 0x79, 0xad, 0x01, 0x15, 0x79,
  0xad, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0xab, 0x5f, 0xaf, 0xad, 0xad,
  0xad
]

/-- Exact 289-byte constant body of `tags-85-h256` (`W2-Opt9`, `N = 91`,
`D = [58, 59×5, 58, 59, 58]`,
SHA-256 `853a2eedad3e63b58014584517283d95c9896c2b14306c5fe88b0f422ba84236`). -/
def tags85H256BodyExpected : ByteArray := ByteArray.mk #[
  0x01, 0x5b, 0x7a, 0x7a, 0x02, 0x80, 0x00, 0x79, 0xaa, 0x88, 0x01, 0x5a, 0x7a, 0x01, 0x5b, 0x7a,
  0x6e, 0x7a, 0x02, 0x82, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7f, 0x79, 0xaa, 0x88, 0x94, 0x90,
  0x01, 0x59, 0x7a, 0x01, 0x5a, 0x7a, 0x01, 0x5b, 0x7a, 0x6f, 0x7a, 0x02, 0x83, 0x00, 0x79, 0xaa,
  0x88, 0x7a, 0x02, 0x80, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7d, 0x79, 0xaa, 0x88, 0x7a, 0x01,
  0x60, 0x7a, 0xa8, 0x88, 0x94, 0x90, 0x01, 0x56, 0x7a, 0x01, 0x57, 0x7a, 0x6e, 0x7a, 0x02, 0x80,
  0x00, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7c, 0x79, 0xaa, 0x88, 0x94, 0x90, 0x01, 0x55, 0x7a, 0x7a,
  0x01, 0x7d, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x58, 0x7a, 0xa8, 0x88, 0x7a, 0x01, 0x56, 0x7a, 0xa8,
  0x88, 0x7a, 0x01, 0x54, 0x7a, 0xa8, 0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x48, 0x79, 0x82, 0x79, 0xad, 0x01, 0x49, 0x79, 0x01,
  0x39, 0x79, 0xad, 0xab, 0x01, 0x47, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x38, 0x79,
  0xad, 0xab, 0x6d, 0x01, 0x49, 0x79, 0x01, 0x45, 0x79, 0x82, 0x79, 0xad, 0x01, 0x35, 0x79, 0xad,
  0xab, 0x01, 0x43, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x34, 0x79, 0xad, 0xab, 0x6d,
  0x01, 0x49, 0x79, 0x01, 0x41, 0x79, 0x82, 0x79, 0xad, 0x01, 0x31, 0x79, 0xad, 0xab, 0x01, 0x3f,
  0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x30, 0x79, 0xad, 0xab, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x39, 0x79, 0x01, 0x2b, 0x79, 0x82, 0x79, 0xad, 0x01,
  0x1b, 0x79, 0xad, 0xab, 0x01, 0x29, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x1a, 0x79,
  0xad, 0xab, 0x6d, 0x6d, 0x01, 0x39, 0x79, 0x01, 0x25, 0x79, 0x82, 0x79, 0xad, 0x01, 0x15, 0x79,
  0xad, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0xab, 0x5f, 0xaf, 0xad, 0xad,
  0xad
]

/-- Exact 289-byte constant body of test-length `W1a` (`tags-87-h256`, `D = [58, 59×8]`,
SHA-256 `bd8ee6e48a950ced4e1db840e5fb1af0215b44e9e1aa2f7fe6ba23b764031082`). -/
def tags87H256TestBodyExpected : ByteArray := ByteArray.mk #[
  0x01, 0x5b, 0x7a, 0x01, 0x5c, 0x7a, 0x6e, 0x7a, 0x02, 0x83, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x02,
  0x80, 0x00, 0x79, 0xaa, 0x88, 0x94, 0x90, 0x01, 0x5a, 0x7a, 0x01, 0x5b, 0x7a, 0x01, 0x5c, 0x7a,
  0x6f, 0x7a, 0x02, 0x84, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x02, 0x81, 0x00, 0x79, 0xaa, 0x88, 0x7a,
  0x01, 0x7e, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x62, 0x7a, 0xa8, 0x88, 0x94, 0x90, 0x01, 0x57, 0x7a,
  0x01, 0x58, 0x7a, 0x01, 0x59, 0x7a, 0x6f, 0x7a, 0x02, 0x83, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x01,
  0x7f, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7a, 0x79, 0xaa, 0x88, 0x94, 0x94, 0x7a, 0x01, 0x5a, 0x7a,
  0xa8, 0x88, 0x01, 0x53, 0x7a, 0x7a, 0x01, 0x7a, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x56, 0x7a, 0xa8,
  0x88, 0x7a, 0x01, 0x54, 0x7a, 0xa8, 0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x48, 0x79, 0x82, 0x79, 0xad, 0x01, 0x49, 0x79, 0x01,
  0x39, 0x79, 0xad, 0xab, 0x01, 0x47, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x38, 0x79,
  0xad, 0xab, 0x6d, 0x01, 0x49, 0x79, 0x01, 0x45, 0x79, 0x82, 0x79, 0xad, 0x01, 0x35, 0x79, 0xad,
  0xab, 0x01, 0x43, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x34, 0x79, 0xad, 0xab, 0x6d,
  0x01, 0x49, 0x79, 0x01, 0x41, 0x79, 0x82, 0x79, 0xad, 0x01, 0x31, 0x79, 0xad, 0xab, 0x01, 0x3f,
  0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x30, 0x79, 0xad, 0xab, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x2c, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x1d,
  0x79, 0xad, 0xab, 0x6d, 0x01, 0x29, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x1a, 0x79,
  0xad, 0xab, 0x6d, 0x01, 0x26, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x17, 0x79, 0xad,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0xab, 0x5f, 0xaf, 0xad, 0xad,
  0xad
]

/-- Exact 289-byte constant body of test-length `W2-Opt9` (`tags-85-h256`, `D = [58, 59×8]`,
SHA-256 `5741406666f94e453751bca2d95134b19ef21f643ce2e0a851cc16bd3a245a04`). -/
def tags85H256TestBodyExpected : ByteArray := ByteArray.mk #[
  0x01, 0x5b, 0x7a, 0x7a, 0x02, 0x80, 0x00, 0x79, 0xaa, 0x88, 0x01, 0x5a, 0x7a, 0x01, 0x5b, 0x7a,
  0x6e, 0x7a, 0x02, 0x82, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7f, 0x79, 0xaa, 0x88, 0x94, 0x90,
  0x01, 0x59, 0x7a, 0x01, 0x5a, 0x7a, 0x01, 0x5b, 0x7a, 0x6f, 0x7a, 0x02, 0x83, 0x00, 0x79, 0xaa,
  0x88, 0x7a, 0x02, 0x80, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7d, 0x79, 0xaa, 0x88, 0x7a, 0x01,
  0x60, 0x7a, 0xa8, 0x88, 0x94, 0x90, 0x01, 0x56, 0x7a, 0x01, 0x57, 0x7a, 0x6e, 0x7a, 0x02, 0x80,
  0x00, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7c, 0x79, 0xaa, 0x88, 0x94, 0x90, 0x01, 0x55, 0x7a, 0x7a,
  0x01, 0x7d, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x58, 0x7a, 0xa8, 0x88, 0x7a, 0x01, 0x56, 0x7a, 0xa8,
  0x88, 0x7a, 0x01, 0x54, 0x7a, 0xa8, 0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x48, 0x79, 0x82, 0x79, 0xad, 0x01, 0x49, 0x79, 0x01,
  0x39, 0x79, 0xad, 0xab, 0x01, 0x47, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x38, 0x79,
  0xad, 0xab, 0x6d, 0x01, 0x49, 0x79, 0x01, 0x45, 0x79, 0x82, 0x79, 0xad, 0x01, 0x35, 0x79, 0xad,
  0xab, 0x01, 0x43, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x34, 0x79, 0xad, 0xab, 0x6d,
  0x01, 0x49, 0x79, 0x01, 0x41, 0x79, 0x82, 0x79, 0xad, 0x01, 0x31, 0x79, 0xad, 0xab, 0x01, 0x3f,
  0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x30, 0x79, 0xad, 0xab, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x2c, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x1d,
  0x79, 0xad, 0xab, 0x6d, 0x01, 0x29, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x1a, 0x79,
  0xad, 0xab, 0x6d, 0x01, 0x26, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x17, 0x79, 0xad,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0xab, 0x5f, 0xaf, 0xad, 0xad,
  0xad
]

theorem tags79H256TurboBody_eq :
    body9 .w1a 91 tag79TurboD = tags79H256TurboBodyExpected := by decide +kernel

theorem tags79H256TurboBody_audit :
    (body9 .w1a 91 tag79TurboD).size = 289 ∧ Certified (body9 .w1a 91 tag79TurboD) 200 := by
  rw [tags79H256TurboBody_eq]; decide +kernel

theorem tags87H256Body_eq :
    body9 .w1a 91 tag87H256D = tags87H256BodyExpected := by decide +kernel

theorem tags87H256Body_audit :
    (body9 .w1a 91 tag87H256D).size = 289 ∧ Certified (body9 .w1a 91 tag87H256D) 200 := by
  rw [tags87H256Body_eq]; decide +kernel

theorem tags85H256Body_eq :
    body9 .w2Opt9 91 tag85H256D = tags85H256BodyExpected := by decide +kernel

theorem tags85H256Body_audit :
    (body9 .w2Opt9 91 tag85H256D).size = 289 ∧ Certified (body9 .w2Opt9 91 tag85H256D) 200 := by
  rw [tags85H256Body_eq]; decide +kernel

theorem tags87H256TestBody_eq :
    body9 .w1a 91 tagH256DTest = tags87H256TestBodyExpected := by decide +kernel

theorem tags87H256TestBody_audit :
    (body9 .w1a 91 tagH256DTest).size = 289 ∧ Certified (body9 .w1a 91 tagH256DTest) 200 := by
  rw [tags87H256TestBody_eq]; decide +kernel

theorem tags85H256TestBody_eq :
    body9 .w2Opt9 91 tagH256DTest = tags85H256TestBodyExpected := by decide +kernel

theorem tags85H256TestBody_audit :
    (body9 .w2Opt9 91 tagH256DTest).size = 289 ∧ Certified (body9 .w2Opt9 91 tagH256DTest) 200 := by
  rw [tags85H256TestBody_eq]; decide +kernel

/-! ### Exact agreement between `tagH256Body` and `body9` -/

theorem tagH256Body_d79_eq_body9 :
    tagH256Body .w1a tag79TurboD = body9 .w1a 91 tag79TurboD := by decide +kernel

theorem tagH256Body_d85_eq_body9 :
    tagH256Body .w2Opt9 tag85H256D = body9 .w2Opt9 91 tag85H256D := by decide +kernel

theorem tagH256Body_d85_eq_expected :
    tagH256Body .w2Opt9 tag85H256D = tags85H256BodyExpected := by
  rw [tagH256Body_d85_eq_body9, tags85H256Body_eq]

theorem tagH256Body_d87_eq_body9 :
    tagH256Body .w1a tag87H256D = body9 .w1a 91 tag87H256D := by decide +kernel

theorem tagH256Body_d87_eq_expected :
    tagH256Body .w1a tag87H256D = tags87H256BodyExpected := by
  rw [tagH256Body_d87_eq_body9, tags87H256Body_eq]

theorem tagH256Body_d87Test_eq_expected :
    tagH256Body .w1a tagH256DTest = tags87H256TestBodyExpected := by decide +kernel

theorem tagH256Body_d85Test_eq_expected :
    tagH256Body .w2Opt9 tagH256DTest = tags85H256TestBodyExpected := by decide +kernel

/-! ### Full script certificates (`3,345 B ≤ 3,600 B`, `201 ≤ 201` ops) -/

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

theorem script_certificate {N bytes ops : ℕ} {cs : Fin N → ByteArray}
    {pub body expected pad : ByteArray}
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

theorem tags79H256Turbo_script {cs : Fin 91 → ByteArray} {pub pad : ByteArray}
    (hc : ∀ j, (cs j).size = 32) (hp : pub.size = 33) (ht : pad.size = 17) :
    let b := body9 .w1a 91 tag79TurboD
    (script cs pub b pad).data.toList = wire cs pub tags79H256TurboBodyExpected pad ∧
      (script cs pub b pad).size = 3345 ∧ Certified (script cs pub b pad) 201 := by
  have hpad : 0 < pad.size ∧ pad.size ≤ 75 := by omega
  simpa only [ht, Nat.reduceAdd, Nat.reduceMul] using
    script_certificate hc hp hpad tags79H256TurboBody_eq tags79H256TurboBody_audit

theorem tags87H256_script (test : Bool) {cs : Fin 91 → ByteArray} {pub pad : ByteArray}
    (hc : ∀ j, (cs j).size = 32) (hp : pub.size = 33) (ht : pad.size = 17) :
    let b := body9 .w1a 91 (if test then tagH256DTest else tag87H256D)
    let expected := if test then tags87H256TestBodyExpected else tags87H256BodyExpected
    (script cs pub b pad).data.toList = wire cs pub expected pad ∧
      (script cs pub b pad).size = 3345 ∧ Certified (script cs pub b pad) 201 := by
  have hpad : 0 < pad.size ∧ pad.size ≤ 75 := by omega
  cases test
  · simpa only [ht, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul] using
      script_certificate hc hp hpad tags87H256Body_eq tags87H256Body_audit
  · simpa only [ht, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul] using
      script_certificate hc hp hpad tags87H256TestBody_eq tags87H256TestBody_audit

theorem tags85H256_script (test : Bool) {cs : Fin 91 → ByteArray} {pub pad : ByteArray}
    (hc : ∀ j, (cs j).size = 32) (hp : pub.size = 33) (ht : pad.size = 17) :
    let b := body9 .w2Opt9 91 (if test then tagH256DTest else tag85H256D)
    let expected := if test then tags85H256TestBodyExpected else tags85H256BodyExpected
    (script cs pub b pad).data.toList = wire cs pub expected pad ∧
      (script cs pub b pad).size = 3345 ∧ Certified (script cs pub b pad) 201 := by
  have hpad : 0 < pad.size ∧ pad.size ≤ 75 := by omega
  cases test
  · simpa only [ht, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul] using
      script_certificate hc hp hpad tags85H256Body_eq tags85H256Body_audit
  · simpa only [ht, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul] using
      script_certificate hc hp hpad tags85H256TestBody_eq tags85H256TestBody_audit

/-! ### General zero-RIPEMD-160 / zero-SHA-1 / zero-HASH160 opcode exclusion -/

abbrev NoRipemd (s : ByteArray) : Prop :=
  (parseScript s).map (fun xs => xs.all cleanItem) = some true

theorem Certified.noRipemd {s : ByteArray} {n : ℕ} (h : Certified s n) : NoRipemd s := by
  obtain ⟨xs, hp, hall⟩ := h.spec.2
  unfold NoRipemd
  rw [hp, Option.map_some, Option.some.injEq, List.all_eq_true]
  intro i hi
  obtain ⟨h1, h2, h3⟩ := hall i hi
  simp [cleanItem, h1, h2, h3]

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
  have h : ∀ x : UInt8, x ≤ 0x60 →
      (x != OP_HASH160 && x != OP_RIPEMD160 && x != OP_SHA1) = true := by decide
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

/-- Single-sig 9-gate `N = 91` schedule (`W1a` or `W2-Opt9`), for any byte-valued limits:
zero `OP_SHA1`, zero `OP_RIPEMD160`, zero `OP_HASH160`. -/
theorem body9_noRipemd (sched : PQSB.TagH256Schedule) {d : Fin 9 → ℕ} (hd : ∀ i, d i ≤ 255) :
    NoRipemd (body9 sched 91 d) := by
  have h₀ : NoRipemd (pick9 sched 91) := by cases sched <;> decide +kernel
  have hgate (i : Fin 9) : NoRipemd (starGate (tagH256GateSigmaFirst d i)
      (tagH256GateDepthSigma d i) (tagH256GateDepthT d i) (tagH256GateDepthA d i)) := by
    have hp := (show ∀ j, tagH256PosB j ≤ 28 by decide) i
    have h := hd i
    apply clean_gate <;> simp only [tagH256GateDepthSigma, tagH256GateDepthT, tagH256GateDepthA,
      tagH256GatePool, tagH256GateRaw] <;> (try split_ifs) <;> omega
  have hrest : NoRipemd (tagH256GatesFrom d 1) := by
    unfold tagH256GatesFrom tagH256GatesRange
    apply clean_concat
    intro i
    have hc := (clean_dropPool (2 * tagH256GateDrops d i)).append (hgate i)
    unfold tagH256GateSegment
    split_ifs
    · exact hc.append clean_sep
    · exact (hc.append (clean_dropPool _)).append clean_sep
  have hs : NoRipemd (nineStars d) := (((hgate 0).append clean_sep).append hrest).append
    (show NoRipemd tagH256HubBody by decide +kernel)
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

/-! ### Dual-52 BIP-143 preimage alignment certificates (`D_6 = 244 B`, `D_9 = 180 B`, `% 64 = 52`) -/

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

theorem tags79H256TurboBody_dualAligned : DualAligned (body9 .w1a 91 tag79TurboD) := by
  rw [tags79H256TurboBody_eq]; unfold DualAligned; decide +kernel

theorem tags85H256Body_dualAligned : DualAligned (body9 .w2Opt9 91 tag85H256D) := by
  rw [tags85H256Body_eq]; unfold DualAligned; decide +kernel

theorem tags87H256Body_dualAligned : DualAligned (body9 .w1a 91 tag87H256D) := by
  rw [tags87H256Body_eq]; unfold DualAligned; decide +kernel

end PQSB.Script.TagsH256Certificates

namespace PQSB.Script

/-! ### Top-level `tagH256Script` size, op-count, and `NoRipemd` certificates -/

/-- Exact script size (`3,345 B ≤ 3,600 B`), consensus op count (`201 ≤ 201`), and zero
160-bit hash (`NoRipemd`) certificate for `tags-79-h256-turbo` (`W1a`). -/
theorem tagH256Script_d79_cert (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33) (hpad : pad.size = 17) :
    (tagH256Script .w1a coms pub pad tag79TurboD).size = 3345 ∧
    (tagH256Script .w1a coms pub pad tag79TurboD).size ≤ 3600 ∧
    countOpsScript (tagH256Script .w1a coms pub pad tag79TurboD) = some 201 ∧
    201 ≤ MAX_OPS ∧
    TagsH256Certificates.NoRipemd (tagH256Script .w1a coms pub pad tag79TurboD) := by
  have heq : tagH256Script .w1a coms pub pad tag79TurboD =
      TagsH256Certificates.script coms pub (TagsH256Certificates.body9 .w1a 91 tag79TurboD) pad := by
    unfold tagH256Script TagsH256Certificates.script
    rw [TagsH256Certificates.tagH256Body_d79_eq_body9]
  rw [heq]
  have h := TagsH256Certificates.tags79H256Turbo_script hc hpub hpad
  exact ⟨h.2.1, by rw [h.2.1]; decide, h.2.2.spec.1, by decide, h.2.2.noRipemd⟩

/-- Exact script size (`3,345 B ≤ 3,600 B`), consensus op count (`201 ≤ 201`), and zero
160-bit hash (`NoRipemd`) certificate for `tags-85-h256` (`W2-Opt9`). -/
theorem tagH256Script_d85_cert (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33) (hpad : pad.size = 17) :
    (tagH256Script .w2Opt9 coms pub pad tag85H256D).size = 3345 ∧
    (tagH256Script .w2Opt9 coms pub pad tag85H256D).size ≤ 3600 ∧
    countOpsScript (tagH256Script .w2Opt9 coms pub pad tag85H256D) = some 201 ∧
    201 ≤ MAX_OPS ∧
    TagsH256Certificates.NoRipemd (tagH256Script .w2Opt9 coms pub pad tag85H256D) := by
  have heq : tagH256Script .w2Opt9 coms pub pad tag85H256D =
      TagsH256Certificates.script coms pub (TagsH256Certificates.body9 .w2Opt9 91 tag85H256D) pad := by
    unfold tagH256Script TagsH256Certificates.script
    rw [TagsH256Certificates.tagH256Body_d85_eq_body9]
  rw [heq]
  have h := TagsH256Certificates.tags85H256_script false hc hpub hpad
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨h.2.1, by rw [h.2.1]; decide, h.2.2.spec.1, by decide, h.2.2.noRipemd⟩

/-- Exact script size (`3,345 B ≤ 3,600 B`), consensus op count (`201 ≤ 201`), and zero
160-bit hash (`NoRipemd`) certificate for `tags-87-h256` (`W1a`). -/
theorem tagH256Script_d87_cert (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33) (hpad : pad.size = 17) :
    (tagH256Script .w1a coms pub pad tag87H256D).size = 3345 ∧
    (tagH256Script .w1a coms pub pad tag87H256D).size ≤ 3600 ∧
    countOpsScript (tagH256Script .w1a coms pub pad tag87H256D) = some 201 ∧
    201 ≤ MAX_OPS ∧
    TagsH256Certificates.NoRipemd (tagH256Script .w1a coms pub pad tag87H256D) := by
  have heq : tagH256Script .w1a coms pub pad tag87H256D =
      TagsH256Certificates.script coms pub (TagsH256Certificates.body9 .w1a 91 tag87H256D) pad := by
    unfold tagH256Script TagsH256Certificates.script
    rw [TagsH256Certificates.tagH256Body_d87_eq_body9]
  rw [heq]
  have h := TagsH256Certificates.tags87H256_script false hc hpub hpad
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨h.2.1, by rw [h.2.1]; decide, h.2.2.spec.1, by decide, h.2.2.noRipemd⟩

/-- **Zero RIPEMD-160 / SHA-1 / HASH160 certificate (`tagH256_noRipemd`):** for EITHER schedule
(`W1a` or `W2-Opt9`) and ANY byte-valued window profile `limits : Fin 9 → ℕ` with even
`tagH256GatePool limits 0 ≤ 78`, the entire `tagH256Script` parses cleanly and contains zero
`OP_SHA1` (`0xa7`), zero `OP_RIPEMD160` (`0xa6`), and zero `OP_HASH160` (`0xa9`) opcodes. -/
theorem tagH256_noRipemd {sched : PQSB.TagH256Schedule} {coms : Fin 91 → ByteArray}
    {pub pad : ByteArray} {limits : Fin 9 → ℕ}
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33) (hpad : pad.size ≤ MAX_PUSH)
    (hlim : ∀ i : Fin 9, limits i ≤ 255)
    (hpool0 : tagH256GatePool limits 0 ≤ 78 ∧ tagH256GatePool limits 0 % 2 = 0) :
    TagsH256Certificates.NoRipemd (tagH256Script sched coms pub pad limits) := by
  have hbody_eq : tagH256Body sched limits = TagsH256Certificates.body9 sched 91 limits := by
    unfold tagH256Body TagsH256Certificates.body9 TagsH256Certificates.nineStars
    rw [TagsH256Certificates.tagH256PickPhase_eq_pick9 sched]
    have hsplit : tagH256GatesFrom limits 0 =
        tagH256GateSegment limits 0 ++ tagH256GatesFrom limits 1 := by
      unfold tagH256GatesFrom tagH256GatesRange
      have hf : (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 9)) =
          0 :: (List.finRange 9).filter (fun i => decide (1 ≤ i.val) && decide (i.val < 9)) := by
        decide
      rw [hf, List.map_cons, concatBytes_cons]
    have hdrops : segwitDropPool (2 * tagH256GateDrops limits 0) =
        TagsH256Certificates.drops (91 - 13 - tagH256GatePool limits 0) := by
      have h2 : 2 * tagH256GateDrops limits 0 = 78 - tagH256GatePool limits 0 := by
        unfold tagH256GateDrops tagH256GatePrevPool
        simp only [Fin.val_zero, ↓reduceDIte]
        omega
      have hev : (78 - tagH256GatePool limits 0) % 2 = 0 := by omega
      rw [h2]
      unfold segwitDropPool TagsH256Certificates.drops
      have h91 : 91 - 13 - tagH256GatePool limits 0 = 78 - tagH256GatePool limits 0 := rfl
      rw [h91, hev]
      simp [Array.replicate_zero]
    rw [hsplit]
    unfold tagH256GateSegment
    simp only [Fin.val_zero, show (0 : ℕ) < 8 by decide, ↓reduceIte, hdrops]
    apply byteArray_eq_of_data_eq
    simp [ByteArray.data_append, List.append_assoc]
  have hbody_nr : TagsH256Certificates.NoRipemd (tagH256Body sched limits) := by
    rw [hbody_eq]
    exact TagsH256Certificates.body9_noRipemd sched hlim
  exact (((TagsH256Certificates.certifiedOwner hpub).append
    (TagsH256Certificates.certifiedPool hc)).noRipemd.append hbody_nr).append
    (TagsH256Certificates.certifiedPush hpad).noRipemd

end PQSB.Script
