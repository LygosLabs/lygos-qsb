/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Kernel-checked bytecode, size, consensus op-count, witness-count, `m = 5` deferred-tag stack
margin, SHA-256 preimage alignment, and `[64..=73]` DER dead-zone certificates for Lygos's
Standard+ Lock (`tags-87`, `opt-87-1b-n84-d6d0`):
* Production `tags-87` (`d = [58, 59, 59, 59, 59, 59, 57, 59, 59]`), matching
  `src/proven.rs::TAGS87_BODY` byte-for-byte (`286` bytes), and
* Test-length `tags-87` (`d = [58, 59×8]`), matching `proven.rs::TAGS87_TEST_BODY`
  byte-for-byte (`286` bytes).

All constant-body byte equalities, op counts, dead-zone audits, and `m = 5` margin bounds are
proved directly in the Lean 4 kernel (`decide +kernel` / `decide`) with zero `sorry`s and zero
custom axioms.
-/
module

public import PQSB.Script.Tag87Bytecode

@[expose] public section

namespace PQSB.Script.Tag87Certificates

/-! ### Exact 286-byte body constants (matching `src/proven.rs`) -/

/-- Exact 286-byte fixed body of every production `tags-87` script (`opt-87-1b-n84-d6d0`,
`d = [58, 59, 59, 59, 59, 59, 57, 59, 59]`), copied byte-for-byte from
`src/proven.rs::TAGS87_BODY` (with the `m = 5` deferred-tag stack margin). -/
def tag87BodyD87Expected : ByteArray := ByteArray.mk #[
  0x01, 0x54, 0x7a, 0x01, 0x55, 0x7a, 0x6e, 0x7a, 0x01, 0x7d, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x7a,
  0x79, 0xa9, 0x88, 0x94, 0x90, 0x01, 0x53, 0x7a, 0x01, 0x54, 0x7a, 0x01, 0x55, 0x7a, 0x6f, 0x7a,
  0x01, 0x7e, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x7b, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x78, 0x79, 0xa9,
  0x88, 0x94, 0x90, 0x7a, 0x01, 0x5a, 0x7a, 0xa6, 0x88, 0x01, 0x50, 0x7a, 0x01, 0x51, 0x7a, 0x01,
  0x52, 0x7a, 0x6f, 0x7a, 0x01, 0x7d, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x79, 0x79, 0xa9, 0x88, 0x7a,
  0x01, 0x74, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x55, 0x7a, 0xa6, 0x88, 0x94, 0x90, 0x01, 0x4d, 0x7a,
  0x7a, 0x01, 0x75, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x50, 0x7a, 0xa6, 0x88, 0x7a, 0x01, 0x4e, 0x7a,
  0xa6, 0x88, 0x7a, 0x01, 0x4c, 0x7a, 0xa6, 0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x01, 0x48, 0x79, 0x82, 0x79, 0xad, 0x01, 0x49, 0x79, 0x01, 0x39, 0x79, 0xad,
  0xab, 0x01, 0x47, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x38, 0x79, 0xad, 0xab, 0x6d,
  0x01, 0x49, 0x79, 0x01, 0x45, 0x79, 0x82, 0x79, 0xad, 0x01, 0x35, 0x79, 0xad, 0xab, 0x01, 0x43,
  0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x34, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x49, 0x79,
  0x01, 0x41, 0x79, 0x82, 0x79, 0xad, 0x01, 0x31, 0x79, 0xad, 0xab, 0x01, 0x3f, 0x79, 0x82, 0x79,
  0xad, 0x01, 0x4a, 0x79, 0x01, 0x30, 0x79, 0xad, 0xab, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x01, 0x2a, 0x79, 0x82, 0x79, 0xad, 0x01, 0x39, 0x79, 0x01, 0x1b, 0x79, 0xad,
  0xab, 0x01, 0x29, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x1a, 0x79, 0xad, 0xab, 0x6d,
  0x01, 0x26, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x17, 0x79, 0xad, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0xab, 0x5f, 0xaf, 0xad, 0xad, 0xad
]

/-- Exact 286-byte fixed body of every test-length `tags-87` script (`d = [58, 59×8]`), copied
byte-for-byte from `src/proven.rs::TAGS87_TEST_BODY`. -/
def tag87BodyDTestExpected : ByteArray := ByteArray.mk #[
  0x01, 0x54, 0x7a, 0x01, 0x55, 0x7a, 0x6e, 0x7a, 0x01, 0x7d, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x7a,
  0x79, 0xa9, 0x88, 0x94, 0x90, 0x01, 0x53, 0x7a, 0x01, 0x54, 0x7a, 0x01, 0x55, 0x7a, 0x6f, 0x7a,
  0x01, 0x7e, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x7b, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x78, 0x79, 0xa9,
  0x88, 0x94, 0x90, 0x7a, 0x01, 0x5a, 0x7a, 0xa6, 0x88, 0x01, 0x50, 0x7a, 0x01, 0x51, 0x7a, 0x01,
  0x52, 0x7a, 0x6f, 0x7a, 0x01, 0x7d, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x79, 0x79, 0xa9, 0x88, 0x7a,
  0x01, 0x74, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x55, 0x7a, 0xa6, 0x88, 0x94, 0x90, 0x01, 0x4d, 0x7a,
  0x7a, 0x01, 0x75, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x50, 0x7a, 0xa6, 0x88, 0x7a, 0x01, 0x4e, 0x7a,
  0xa6, 0x88, 0x7a, 0x01, 0x4c, 0x7a, 0xa6, 0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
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

/-- Kernel-checked byte-for-byte equality of `tag87Body tag87D87` with
`src/proven.rs::TAGS87_BODY` (286 bytes). -/
theorem tag87BodyD87_eq : tag87Body tag87D87 = tag87BodyD87Expected := by
  decide +kernel

/-- Kernel-checked byte-for-byte equality of `tag87Body tag87DTest` with
`src/proven.rs::TAGS87_TEST_BODY` (286 bytes). -/
theorem tag87BodyDTest_eq : tag87Body tag87DTest = tag87BodyDTestExpected := by
  decide +kernel

theorem tag87PickPhase_size : tag87PickPhase.size = 120 := by decide +kernel
theorem tag87BodyD87_size : (tag87Body tag87D87).size = 286 := by
  rw [tag87BodyD87_eq]; decide +kernel
theorem tag87BodyDTest_size : (tag87Body tag87DTest).size = 286 := by
  rw [tag87BodyDTest_eq]; decide +kernel

/-! ### Exact script size certificates (`2,103 B <= 3,600 B`) -/

theorem encodePush_size_17 {b : ByteArray} (hb : b.size = 17) : (encodePush b).size = 18 := by
  have he : encodePush b = ByteArray.mk #[UInt8.ofNat 17] ++ b := by simp [encodePush, hb]
  rw [he, ByteArray.size_append, hb]
  rfl

/-- General script size theorem for any `tags-87` window profile whose body is 286 bytes:
`35 (owner) + 84 * 21 (pool) + 286 (body) + 18 (pad) = 2,103 B`. -/
theorem tag87Script_size_of_body (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 17)
    (hbody : (tag87Body limits).size = 286) :
    (tag87Script coms pub pad limits).size = 2103 := by
  unfold tag87Script
  simp only [ByteArray.size_append, starOwnerPrefix_size hpub, segwitPushComs_size coms hc,
    hbody, encodePush_size_17 hpad]

/-- Every production `tags-87` script has exact size `2,103 B <= 3,600 B`. -/
theorem tag87Script_d87_size (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 17) :
    (tag87Script coms pub pad tag87D87).size = 2103 ∧
    (tag87Script coms pub pad tag87D87).size ≤ 3600 := by
  have h := tag87Script_size_of_body coms pub pad tag87D87 hc hpub hpad tag87BodyD87_size
  exact ⟨h, by omega⟩

/-- Every test-length `tags-87` script has exact size `2,103 B <= 3,600 B`. -/
theorem tag87Script_dTest_size (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 17) :
    (tag87Script coms pub pad tag87DTest).size = 2103 ∧
    (tag87Script coms pub pad tag87DTest).size ≤ 3600 := by
  have h := tag87Script_size_of_body coms pub pad tag87DTest hc hpub hpad tag87BodyDTest_size
  exact ⟨h, by omega⟩

/-! ### Exact byte-level decomposition (matching `src/proven.rs::tags_87_script`) -/

private theorem concatBytes_data_toList (xs : List ByteArray) :
    (concatBytes xs).data.toList = (xs.map fun b => b.data.toList).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [concatBytes_cons, ByteArray.data_append, Array.toList_append, ih]
    rfl

private theorem encodePush_20_toList {b : ByteArray} (hb : b.size = 20) :
    (encodePush b).data.toList = 0x14 :: b.data.toList := by
  have he : encodePush b = ByteArray.mk #[0x14] ++ b := by simp [encodePush, hb]
  rw [he, ByteArray.data_append, Array.toList_append]; rfl

private theorem encodePush_33_toList {b : ByteArray} (hb : b.size = 33) :
    (encodePush b).data.toList = 0x21 :: b.data.toList := by
  have he : encodePush b = ByteArray.mk #[0x21] ++ b := by simp [encodePush, hb]
  rw [he, ByteArray.data_append, Array.toList_append]; rfl

private theorem encodePush_17_toList {b : ByteArray} (hb : b.size = 17) :
    (encodePush b).data.toList = 0x11 :: b.data.toList := by
  have he : encodePush b = ByteArray.mk #[0x11] ++ b := by simp [encodePush, hb]
  rw [he, ByteArray.data_append, Array.toList_append]; rfl

private theorem pushComs_20_toList {N : ℕ} (coms : Fin N → ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) :
    (concatBytes (((List.finRange N).reverse.map coms).map encodePush)).data.toList =
      ((List.finRange N).reverse.map fun j => 0x14 :: (coms j).data.toList).flatten := by
  rw [concatBytes_data_toList, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  exact encodePush_20_toList (hcoms j)

/-- General byte-level decomposition matching `src/proven.rs::tags_87_script`
for any window profile `limits` with verified constant body `body`. -/
theorem tag87Script_bytes_of_body (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) (body : ByteArray)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 17)
    (hbody : tag87Body limits = body) :
    (tag87Script coms pub pad limits).data.toList =
      (0x21 :: pub.data.toList ++ [OP_CHECKSIGVERIFY]) ++
      ((List.finRange 84).reverse.map fun j => 0x14 :: (coms j).data.toList).flatten ++
      body.data.toList ++
      (0x11 :: pad.data.toList) := by
  unfold tag87Script starOwnerPrefix
  rw [hbody, segwitPushComs_eq coms]
  simp only [ByteArray.data_append, Array.toList_append, encodePush_33_toList hpub,
    encodePush_17_toList hpad, pushComs_20_toList coms hc]

/-- Exact byte-level theorem for every production `tags-87` script (286-byte `TAGS87_BODY`). -/
theorem tag87Script_d87_bytes (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 17) :
    (tag87Script coms pub pad tag87D87).data.toList =
      (0x21 :: pub.data.toList ++ [OP_CHECKSIGVERIFY]) ++
      ((List.finRange 84).reverse.map fun j => 0x14 :: (coms j).data.toList).flatten ++
      tag87BodyD87Expected.data.toList ++
      (0x11 :: pad.data.toList) :=
  tag87Script_bytes_of_body coms pub pad tag87D87 tag87BodyD87Expected hc hpub hpad tag87BodyD87_eq

/-- Exact byte-level theorem for every test-length `tags-87` script (286-byte `TAGS87_TEST_BODY`). -/
theorem tag87Script_dTest_bytes (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 17) :
    (tag87Script coms pub pad tag87DTest).data.toList =
      (0x21 :: pub.data.toList ++ [OP_CHECKSIGVERIFY]) ++
      ((List.finRange 84).reverse.map fun j => 0x14 :: (coms j).data.toList).flatten ++
      tag87BodyDTestExpected.data.toList ++
      (0x11 :: pad.data.toList) :=
  tag87Script_bytes_of_body coms pub pad tag87DTest tag87BodyDTestExpected hc hpub hpad
    tag87BodyDTest_eq

/-! ### Exact consensus op-count certificates (`201 <= 201`) -/

private theorem parse_pushes_zero_ops {bs : List ByteArray} (hbs : ∀ b ∈ bs, b.size ≤ MAX_PUSH) :
    ∃ items, parseScript (concatBytes (bs.map encodePush)) = some items ∧
      (∀ s, countOpsItemsAux items s = 0) ∧
      (bs ≠ [] → ∀ s, lastSmallAfter items s = none) := by
  induction bs with
  | nil =>
    exact ⟨[], parseScript_empty, fun _ => rfl, fun h => absurd rfl h⟩
  | cons b bs ih =>
    obtain ⟨op, hop, hp⟩ := parseScript_encodePush (hbs b (by simp))
    obtain ⟨rest, hprest, hcnt, hlast⟩ := ih (fun b' hb' => hbs b' (by simp [hb']))
    refine ⟨{ opcode := op, pushData := some b, rawLen := (encodePush b).size } :: rest, ?_, ?_, ?_⟩
    · rw [List.map_cons, concatBytes_cons]
      exact parseScript_append hp hprest
    · intro s
      simp [countOpsItemsAux, hcnt]
    · intro _ s
      cases bs with
      | nil =>
        rw [List.map_nil, concatBytes_nil, parseScript_empty] at hprest
        cases hprest
        simp [lastSmallAfter]
      | cons b2 bs2 =>
        simp only [lastSmallAfter, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        exact hlast (by simp) none

theorem tag87BodyD87_ops : countOpsScript (tag87Body tag87D87) = some 200 := by
  rw [tag87BodyD87_eq]; decide +kernel

theorem tag87BodyDTest_ops : countOpsScript (tag87Body tag87DTest) = some 200 := by
  rw [tag87BodyDTest_eq]; decide +kernel

/-- General consensus op-count theorem: any `tag87Script` with a 200-op body has exact
consensus op count `201 <= MAX_OPS` (1 owner + 0 pool pushes + 200 body = 201). -/
theorem tag87Script_ops_of_body (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (hbodyOps : countOpsScript (tag87Body limits) = some 200) :
    countOpsScript (tag87Script coms pub pad limits) = some 201 ∧
    201 ≤ MAX_OPS := by
  obtain ⟨opPub, -, hpPub⟩ := parseScript_encodePush hpub
  obtain ⟨opPad, -, hpPad⟩ := parseScript_encodePush hpad
  have hcheck : ∀ b ∈ (List.finRange 84).reverse.map coms, b.size ≤ MAX_PUSH := by
    intro b hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    rw [hc]; decide
  obtain ⟨iPool, hpPool, hcPool, hlPool⟩ := parse_pushes_zero_ops hcheck
  unfold countOpsScript at hbodyOps
  cases hpBody : parseScript (tag87Body limits) with
  | none => simp [hpBody] at hbodyOps
  | some iBody =>
    simp only [hpBody, Option.map_some, Option.some.injEq] at hbodyOps
    have hpOwner : parseScript (starOwnerPrefix pub) =
        some [{ opcode := opPub, pushData := some pub, rawLen := (encodePush pub).size },
              opItem OP_CHECKSIGVERIFY] :=
      parse_append' hpPub (parse_ops [OP_CHECKSIGVERIFY] (by decide)) rfl
    have hpPool' : parseScript (segwitPushComs coms) = some iPool := by
      rw [segwitPushComs_eq coms]; exact hpPool
    have hpFull : parseScript (tag87Script coms pub pad limits) =
        some (([{ opcode := opPub, pushData := some pub, rawLen := (encodePush pub).size },
                opItem OP_CHECKSIGVERIFY] ++ iPool) ++
              iBody ++
              [{ opcode := opPad, pushData := some pad, rawLen := (encodePush pad).size }]) := by
      unfold tag87Script
      exact parseScript_append
        (parseScript_append (parseScript_append hpOwner hpPool') hpBody) hpPad
    have hPoolNe : (List.finRange 84).reverse.map coms ≠ [] := by
      intro h0
      have hlen := congrArg List.length h0
      simp only [List.length_map, List.length_reverse, List.length_finRange, List.length_nil] at hlen
      omega
    refine ⟨?_, by decide⟩
    unfold countOpsScript
    rw [hpFull, Option.map_some, Option.some.injEq]
    simp only [countOpsItemsAux_append, lastSmallAfter_append, hcPool, hlPool hPoolNe, hbodyOps]
    have howner : countOpsItemsAux
        [{ opcode := opPub, pushData := some pub, rawLen := (encodePush pub).size },
         opItem OP_CHECKSIGVERIFY] none = 1 := by
      simp [countOpsItemsAux, OP_CHECKSIGVERIFY, OP_CHECKMULTISIG, OP_CHECKMULTISIGVERIFY]
    have hpad0 : ∀ s, countOpsItemsAux
        [{ opcode := opPad, pushData := some pad, rawLen := (encodePush pad).size }] s = 0 := by
      intro s; simp [countOpsItemsAux]
    rw [howner, hpad0]

/-- Production `tags-87`: exact consensus op count `201 <= 201`. -/
theorem tag87Script_d87_ops (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH) :
    countOpsScript (tag87Script coms pub pad tag87D87) = some 201 ∧
    201 ≤ MAX_OPS :=
  tag87Script_ops_of_body coms pub pad tag87D87 hc hpub hpad tag87BodyD87_ops

/-- Test-length `tags-87`: exact consensus op count `201 <= 201`. -/
theorem tag87Script_dTest_ops (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH) :
    countOpsScript (tag87Script coms pub pad tag87DTest) = some 201 ∧
    201 ≤ MAX_OPS :=
  tag87Script_ops_of_body coms pub pad tag87DTest hc hpub hpad tag87BodyDTest_ops

/-! ### Exact witness item count certificates (`54 <= 100`, payload `53 <= 100`) -/

theorem tag87Witness_counts (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sc : ByteArray) :
    (mkTag87Witness ownerSig wNums tags Sigma B A T).length = 53 ∧
    (mkTag87Witness ownerSig wNums tags Sigma B A T).length ≤ 100 ∧
    (mkTag87WireWitness ownerSig wNums tags Sigma B A T sc).length = 54 ∧
    (mkTag87WireWitness ownerSig wNums tags Sigma B A T sc).length ≤ 100 := by
  have h53 := mkTag87Witness_length ownerSig wNums tags Sigma B A T
  have h54 := mkTag87WireWitness_length ownerSig wNums tags Sigma B A T sc
  exact ⟨h53, by omega, h54, by omega⟩

/-! ### Kernel-checked `[64..=73]` DER dead-zone exclusion across all 9 gates -/

/-- Production `tags-87` (`d = [58, 59×5, 57, 59, 59]`): **0 dead-zone hits in `[64..=73]`**
at every gate `0..8`. -/
theorem tag87D87_deadZone_zero_hits :
    ∀ i : Fin 9, tag87GateDeadZoneHits tag87D87 i = 0 := by
  decide

/-- Full gate/dead-zone audit for production `tags-87` (`0` dead-zone hits, exact `B_i` depth
`= limits i`, even monotonic pool). -/
theorem tag87D87_deadZone_audit : tag87DeadZoneFree tag87D87 = true := by
  decide

/-- Test-length `tags-87` (`d = [58, 59×8]`): **0 dead-zone hits in `[64..=73]`** at every
gate `0..8`. -/
theorem tag87DTest_deadZone_zero_hits :
    ∀ i : Fin 9, tag87GateDeadZoneHits tag87DTest i = 0 := by
  decide

/-- Full gate/dead-zone audit for test-length `tags-87`. -/
theorem tag87DTest_deadZone_audit : tag87DeadZoneFree tag87DTest = true := by
  decide

/-! ### `m = 5` deferred-tag stack margin certificates

Placing `Tag(4..0)` at `W[33..37]` (5 slots deeper than the pool boundary, below `A(4..8)` at
`W[38..42]`) ensures that at every tag check `k ∈ Fin 5`, the fixed `OP_ROLL` depth
`tag87TagCheckDepth k ∈ [90, 85, 80, 78, 76]` satisfies:
1. `tag87TagCheckMargin k ≥ 5` (`[9, 6, 5, 5, 5]`),
2. `tag87TagCheckDepth k = tag87TagCheckTop k + tag87TagCheckPoolAfter k + tag87TagCheckMargin k`,
3. Even in the cumulative worst case where ALL `k` earlier tag checks AND the current tag check
   skipped removing an element from `pool` (so `pool` retains `tag87TagCheckPoolAfter k + 1 + k`
   items), the fixed `OP_ROLL` depth still satisfies
   `tag87TagCheckTop k + (tag87TagCheckPoolAfter k + 1 + k) ≤ tag87TagCheckDepth k`.
Consequently, **no fixed tag `OP_ROLL` can ever touch any commitment in `pool`**. -/

/-- Exact `m = 5` deferred-tag margin invariants for all 5 tag checks `k : Fin 5`. -/
theorem tag87_tag_margin_ge_five :
    ∀ k : Fin 5,
      5 ≤ tag87TagCheckMargin k ∧
      tag87TagCheckDepth k =
        tag87TagCheckTop k + tag87TagCheckPoolAfter k + tag87TagCheckMargin k ∧
      tag87TagCheckTop k + (tag87TagCheckPoolAfter k + 1 + k.val) ≤ tag87TagCheckDepth k := by
  decide

/-- **Operational `m = 5` pool-isolation theorem:** on ANY stack of shape
`rolled :: topRest ++ poolCur ++ belowCur` where `topRest.length = tag87TagCheckTop k - 1` and
`poolCur.length ≤ tag87TagCheckPoolAfter k + 1 + k.val` (covering both honest runs and the
worst-case adversary where every prior and current tag variable `OP_ROLL` missed `pool`),
executing `<tag87TagCheckDepth k> OP_ROLL` ALWAYS extracts an item strictly from `belowCur` and
leaves `poolCur` completely untouched. -/
theorem tag87_fixed_tag_roll_never_touches_pool {ops : CryptoOps} {ver : SigVersion}
    {script : ByteArray} (k : Fin 5) {rolled : ByteArray}
    {topRest poolCur belowCur : List ByteArray}
    (htop : topRest.length = tag87TagCheckTop k - 1)
    (hpool : poolCur.length ≤ tag87TagCheckPoolAfter k + 1 + k.val)
    {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script
      (encodeSmallInt (tag87TagCheckDepth k) ++ ByteArray.mk #[OP_ROLL])
      (mkSt (rolled :: (topRest ++ (poolCur ++ belowCur))) n pc pb) st') :
    let idx := tag87TagCheckDepth k - (1 + topRest.length + poolCur.length)
    ∃ tagItem,
      1 + topRest.length + poolCur.length ≤ tag87TagCheckDepth k ∧
      belowCur[idx]? = some tagItem ∧
      st' = mkSt (tagItem :: rolled :: (topRest ++ (poolCur ++ belowCur.eraseIdx idx)))
        (n + 1) (pc + (encodeSmallInt (tag87TagCheckDepth k)).size + 1) pb := by
  have hmargin := tag87_tag_margin_ge_five k
  have htop_pos : 1 ≤ tag87TagCheckTop k := by fin_cases k <;> decide
  have hd_lt : tag87TagCheckDepth k < 2 ^ 31 := by fin_cases k <;> decide
  have hpref_le : 1 + topRest.length + poolCur.length ≤ tag87TagCheckDepth k := by omega
  have hdec := decodeNum_encodeNum_nat hd_lt
  rw [runs_iff_of_parse (parse_append' (parse_num hd_lt) (parse_ops [OP_ROLL] (by decide)) rfl)]
    at hrun
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalOps_cons,
    evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right] at hrun
  obtain ⟨st1, h1, h2⟩ := hrun
  obtain ⟨-, -, rfl⟩ := (step_num_iff hd_lt).mp h1
  obtain ⟨y, R, d, x, hcons, hdec', hget, -, -, rfl⟩ := step_roll_iff.mp h2
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
  rw [hdec] at hdec'
  have hd_eq : d = tag87TagCheckDepth k := by have := Option.some.inj hdec'; omega
  subst hd_eq
  set pref := rolled :: (topRest ++ poolCur)
  have hpref_len : pref.length = 1 + topRest.length + poolCur.length := by
    simp only [pref, List.length_cons, List.length_append]
    omega
  have hpref_le' : pref.length ≤ tag87TagCheckDepth k := by
    rw [hpref_len]; exact hpref_le
  have hsplit : rolled :: (topRest ++ (poolCur ++ belowCur)) = pref ++ belowCur := by
    simp [pref, List.append_assoc]
  have herase : ∀ (l₁ l₂ : List ByteArray) (m : ℕ), l₁.length ≤ m →
      (l₁ ++ l₂).eraseIdx m = l₁ ++ l₂.eraseIdx (m - l₁.length) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ m _; simp
    | cons a l₁ ih =>
      intro l₂ m hm
      cases m with
      | zero => simp at hm
      | succ m' =>
        simp only [List.cons_append, List.eraseIdx_cons_succ, List.length_cons,
          Nat.succ_sub_succ]
        rw [ih l₂ m' (by simp at hm; omega)]
  rw [hsplit] at hget
  rw [List.getElem?_append_right hpref_le', hpref_len] at hget
  refine ⟨x, hpref_le, hget, ?_⟩
  rw [hsplit, herase pref belowCur (tag87TagCheckDepth k) hpref_le', hpref_len]
  simp [pref, List.append_assoc]

/-! ### SHA-256 BIP-143 preimage alignment certificates (`D_6 = 244 B`, `D_9 = 180 B`, both `mod 64 = 52`) -/

/-- Exact scriptCode tail lengths after `OP_CODESEPARATOR` 6 (`D_6`) and 9 (`D_9`) for `tags-87`,
proving BIP-143 preimage lengths `156 + 1 + 87 = 244` and `156 + 1 + 23 = 180` both satisfy
`pre_len % 64 = 52` (4-compression floor on both Mode-5 `nLockTime` and `0x81` `nSequence`). -/
theorem tag87_d6_d9_alignment (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hpad : pad.size = 17) :
    ((tag87CodeAfterSep coms pub pad tag87D87 ⟨6, by omega⟩).size = 87 ∧
     156 + 1 + (tag87CodeAfterSep coms pub pad tag87D87 ⟨6, by omega⟩).size = 244 ∧
     (156 + 1 + (tag87CodeAfterSep coms pub pad tag87D87 ⟨6, by omega⟩).size) % 64 = 52) ∧
    ((tag87CodeAfterSep coms pub pad tag87D87 ⟨9, by omega⟩).size = 23 ∧
     156 + 1 + (tag87CodeAfterSep coms pub pad tag87D87 ⟨9, by omega⟩).size = 180 ∧
     (156 + 1 + (tag87CodeAfterSep coms pub pad tag87D87 ⟨9, by omega⟩).size) % 64 = 52) := by
  have h6 : (tag87GatesFrom tag87D87 6).size = 64 := by decide +kernel
  have h9 : (tag87GatesFrom tag87D87 9).size = 0 := by decide +kernel
  have hhub : (starHub 0 15 3 pad).size = 23 := by
    rw [starHub_size, encodePush_size_17 hpad]; decide +kernel
  simp only [tag87CodeAfterSep, show (6 : ℕ) ≠ 0 by omega, show (9 : ℕ) ≠ 0 by omega, ↓reduceIte,
    ByteArray.size_append, h6, h9, hhub]
  decide

end PQSB.Script.Tag87Certificates
