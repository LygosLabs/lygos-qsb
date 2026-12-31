/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Kernel-checked bytecode, size, consensus op-count, witness-count, SHA-256 preimage alignment,
and `[64..=73]` DER dead-zone certificates for Lygos's Standard Lock v2 family:
* `tags-80-v2` (`opt-v2-57-58-d5d6`, `d = [59, 59, 59, 59, 59, 57, 58, 59]`), matching
  `src/proven.rs::TAGS80V2_BODY` byte-for-byte,
* `tags-88-v2` (`d = [58, 59, 59, 59, 59, 57, 58, 59]`), parameterized with the same `282 B`
  body emitter, and
* `tags-80-v2-test` (`d = [59×8]`), matching `proven.rs::TAGS80V2_TEST_BODY` byte-for-byte.

All constant-body byte equalities, op counts, and dead-zone audits are proved directly in the
Lean 4 kernel (`decide +kernel` / `decide`) with zero `sorry`s and zero custom axioms.
-/
module

public import PQSB.Script.TagV2Bytecode

@[expose] public section

namespace PQSB.Script.TagV2Certificates

/-! ### Exact 282-byte body constants (matching `src/proven.rs`) -/

/-- Exact 282-byte fixed body of every production `tags-80-v2` script (`opt-v2-57-58-d5d6`,
`d = [59, 59, 59, 59, 59, 57, 58, 59]`), copied byte-for-byte from
`src/proven.rs::TAGS80V2_BODY`. -/
def tagV2BodyD80Expected : ByteArray := ByteArray.mk #[
  0x01, 0x72, 0x7a, 0x01, 0x73, 0x7a, 0x6e, 0x7a, 0x02, 0x96, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x02,
  0x93, 0x00, 0x79, 0xa9, 0x88, 0x94, 0x90, 0x01, 0x71, 0x7a, 0x01, 0x72, 0x7a, 0x01, 0x73, 0x7a,
  0x6f, 0x7a, 0x02, 0x97, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x02, 0x94, 0x00, 0x79, 0xa9, 0x88, 0x7a,
  0x02, 0x91, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x77, 0x7a, 0xa6, 0x88, 0x94, 0x90, 0x01, 0x6e,
  0x7a, 0x01, 0x6f, 0x7a, 0x6e, 0x7a, 0x02, 0x94, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x02, 0x90, 0x00,
  0x79, 0xa9, 0x88, 0x94, 0x90, 0x01, 0x6d, 0x7a, 0x7a, 0x02, 0x91, 0x00, 0x79, 0xa9, 0x88, 0x7a,
  0x01, 0x6f, 0x7a, 0xa6, 0x88, 0x7a, 0x01, 0x6d, 0x7a, 0xa6, 0x88, 0x7a, 0x01, 0x6b, 0x7a, 0xa6,
  0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x46, 0x79, 0x01,
  0x46, 0x79, 0x82, 0x79, 0xad, 0x01, 0x39, 0x79, 0xad, 0xab, 0x01, 0x44, 0x79, 0x82, 0x79, 0xad,
  0x01, 0x47, 0x79, 0x01, 0x38, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x46, 0x79, 0x01, 0x42, 0x79, 0x82,
  0x79, 0xad, 0x01, 0x35, 0x79, 0xad, 0xab, 0x01, 0x40, 0x79, 0x82, 0x79, 0xad, 0x01, 0x47, 0x79,
  0x01, 0x34, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x46, 0x79, 0x01, 0x3e, 0x79, 0x82, 0x79, 0xad, 0x01,
  0x31, 0x79, 0xad, 0xab, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x2c, 0x79, 0x82,
  0x79, 0xad, 0x01, 0x39, 0x79, 0x01, 0x20, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x39, 0x79, 0x01, 0x2a,
  0x79, 0x82, 0x79, 0xad, 0x01, 0x1d, 0x79, 0xad, 0xab, 0x01, 0x1b, 0x79, 0x82, 0x79, 0xad, 0x01,
  0x3b, 0x79, 0x01, 0x1b, 0x79, 0xad, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0xab, 0xad, 0x5c, 0xaf, 0xad, 0xad, 0xad
]

/-- Exact 282-byte fixed body of every `tags-88-v2` script
(`d = [58, 59, 59, 59, 59, 57, 58, 59]`). -/
def tagV2BodyD88Expected : ByteArray := ByteArray.mk #[
  0x01, 0x72, 0x7a, 0x01, 0x73, 0x7a, 0x6e, 0x7a, 0x02, 0x96, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x02,
  0x93, 0x00, 0x79, 0xa9, 0x88, 0x94, 0x90, 0x01, 0x71, 0x7a, 0x01, 0x72, 0x7a, 0x01, 0x73, 0x7a,
  0x6f, 0x7a, 0x02, 0x97, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x02, 0x94, 0x00, 0x79, 0xa9, 0x88, 0x7a,
  0x02, 0x91, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x77, 0x7a, 0xa6, 0x88, 0x94, 0x90, 0x01, 0x6e,
  0x7a, 0x01, 0x6f, 0x7a, 0x6e, 0x7a, 0x02, 0x94, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x02, 0x90, 0x00,
  0x79, 0xa9, 0x88, 0x94, 0x90, 0x01, 0x6d, 0x7a, 0x7a, 0x02, 0x91, 0x00, 0x79, 0xa9, 0x88, 0x7a,
  0x01, 0x6f, 0x7a, 0xa6, 0x88, 0x7a, 0x01, 0x6d, 0x7a, 0xa6, 0x88, 0x7a, 0x01, 0x6b, 0x7a, 0xa6,
  0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x45, 0x79, 0x82,
  0x79, 0xad, 0x01, 0x46, 0x79, 0x01, 0x39, 0x79, 0xad, 0xab, 0x01, 0x44, 0x79, 0x82, 0x79, 0xad,
  0x01, 0x47, 0x79, 0x01, 0x38, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x46, 0x79, 0x01, 0x42, 0x79, 0x82,
  0x79, 0xad, 0x01, 0x35, 0x79, 0xad, 0xab, 0x01, 0x40, 0x79, 0x82, 0x79, 0xad, 0x01, 0x47, 0x79,
  0x01, 0x34, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x46, 0x79, 0x01, 0x3e, 0x79, 0x82, 0x79, 0xad, 0x01,
  0x31, 0x79, 0xad, 0xab, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x2c, 0x79, 0x82,
  0x79, 0xad, 0x01, 0x39, 0x79, 0x01, 0x20, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x39, 0x79, 0x01, 0x2a,
  0x79, 0x82, 0x79, 0xad, 0x01, 0x1d, 0x79, 0xad, 0xab, 0x01, 0x1b, 0x79, 0x82, 0x79, 0xad, 0x01,
  0x3b, 0x79, 0x01, 0x1b, 0x79, 0xad, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0xab, 0xad, 0x5c, 0xaf, 0xad, 0xad, 0xad
]

/-- Exact 282-byte fixed body of every test-length `tags-80-v2` script (`d = [59×8]`), copied
byte-for-byte from `src/proven.rs::TAGS80V2_TEST_BODY`. -/
def tagV2BodyDTestExpected : ByteArray := ByteArray.mk #[
  0x01, 0x72, 0x7a, 0x01, 0x73, 0x7a, 0x6e, 0x7a, 0x02, 0x96, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x02,
  0x93, 0x00, 0x79, 0xa9, 0x88, 0x94, 0x90, 0x01, 0x71, 0x7a, 0x01, 0x72, 0x7a, 0x01, 0x73, 0x7a,
  0x6f, 0x7a, 0x02, 0x97, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x02, 0x94, 0x00, 0x79, 0xa9, 0x88, 0x7a,
  0x02, 0x91, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x77, 0x7a, 0xa6, 0x88, 0x94, 0x90, 0x01, 0x6e,
  0x7a, 0x01, 0x6f, 0x7a, 0x6e, 0x7a, 0x02, 0x94, 0x00, 0x79, 0xa9, 0x88, 0x7a, 0x02, 0x90, 0x00,
  0x79, 0xa9, 0x88, 0x94, 0x90, 0x01, 0x6d, 0x7a, 0x7a, 0x02, 0x91, 0x00, 0x79, 0xa9, 0x88, 0x7a,
  0x01, 0x6f, 0x7a, 0xa6, 0x88, 0x7a, 0x01, 0x6d, 0x7a, 0xa6, 0x88, 0x7a, 0x01, 0x6b, 0x7a, 0xa6,
  0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x46, 0x79, 0x01,
  0x46, 0x79, 0x82, 0x79, 0xad, 0x01, 0x39, 0x79, 0xad, 0xab, 0x01, 0x44, 0x79, 0x82, 0x79, 0xad,
  0x01, 0x47, 0x79, 0x01, 0x38, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x46, 0x79, 0x01, 0x42, 0x79, 0x82,
  0x79, 0xad, 0x01, 0x35, 0x79, 0xad, 0xab, 0x01, 0x40, 0x79, 0x82, 0x79, 0xad, 0x01, 0x47, 0x79,
  0x01, 0x34, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x46, 0x79, 0x01, 0x3e, 0x79, 0x82, 0x79, 0xad, 0x01,
  0x31, 0x79, 0xad, 0xab, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x2e, 0x79, 0x82, 0x79,
  0xad, 0x01, 0x3b, 0x79, 0x01, 0x22, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x2b, 0x79, 0x82, 0x79, 0xad,
  0x01, 0x3b, 0x79, 0x01, 0x1f, 0x79, 0xad, 0xab, 0x6d, 0x01, 0x1b, 0x79, 0x82, 0x79, 0xad, 0x01,
  0x3b, 0x79, 0x01, 0x1b, 0x79, 0xad, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0xab, 0xad, 0x5c, 0xaf, 0xad, 0xad, 0xad
]

/-- Kernel-checked byte-for-byte equality of `tagV2Body tagV2D80` with
`src/proven.rs::TAGS80V2_BODY` (282 bytes). -/
theorem tagV2BodyD80_eq : tagV2Body tagV2D80 = tagV2BodyD80Expected := by
  decide +kernel

/-- Kernel-checked byte-for-byte equality of `tagV2Body tagV2D88` (`tags-88-v2`, 282 bytes). -/
theorem tagV2BodyD88_eq : tagV2Body tagV2D88 = tagV2BodyD88Expected := by
  decide +kernel

/-- Kernel-checked byte-for-byte equality of `tagV2Body tagV2DTest` with
`src/proven.rs::TAGS80V2_TEST_BODY` (282 bytes). -/
theorem tagV2BodyDTest_eq : tagV2Body tagV2DTest = tagV2BodyDTestExpected := by
  decide +kernel

theorem tagV2PickPhase_size : tagV2PickPhase.size = 113 := by decide +kernel
theorem tagV2BodyD80_size : (tagV2Body tagV2D80).size = 282 := by rw [tagV2BodyD80_eq]; decide +kernel
theorem tagV2BodyD88_size : (tagV2Body tagV2D88).size = 282 := by rw [tagV2BodyD88_eq]; decide +kernel
theorem tagV2BodyDTest_size : (tagV2Body tagV2DTest).size = 282 := by
  rw [tagV2BodyDTest_eq]; decide +kernel

/-! ### Exact script size certificates (`3,592 B <= 3,600 B`) -/

theorem encodePush_size_16 {b : ByteArray} (hb : b.size = 16) : (encodePush b).size = 17 := by
  have he : encodePush b = ByteArray.mk #[UInt8.ofNat 16] ++ b := by simp [encodePush, hb]
  rw [he, ByteArray.size_append, hb]
  rfl

theorem tagV2DualBankPool_size (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) :
    (tagV2DualBankPool shared bank0 bank1).size = 3258 := by
  unfold tagV2DualBankPool
  rw [ByteArray.size_append, dualBankIfElse_size, segwitPushComs_size shared hs]
  have h0 : (concatBytes (((List.finRange 41).reverse.map bank0).map encodePush)).size = 21 * 41 := by
    rw [← segwitPushComs_eq bank0, segwitPushComs_size bank0 hb0]
  have h1 : (concatBytes (((List.finRange 41).reverse.map bank1).map encodePush)).size = 21 * 41 := by
    rw [← segwitPushComs_eq bank1, segwitPushComs_size bank1 hb1]
  rw [h0, h1]

/-- General script size theorem for any window profile whose body is 282 bytes. -/
theorem tagV2Script_size_of_body (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 16)
    (hbody : (tagV2Body limits).size = 282) :
    (tagV2Script shared bank0 bank1 pub pad limits).size = 3592 := by
  unfold tagV2Script
  simp only [ByteArray.size_append, starOwnerPrefix_size hpub,
    tagV2DualBankPool_size shared bank0 bank1 hs hb0 hb1, hbody, encodePush_size_16 hpad]

/-- Every production `tags-80-v2` script has exact size `3,592 B <= 3,600 B`. -/
theorem tagV2Script_d80_size (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 16) :
    (tagV2Script shared bank0 bank1 pub pad tagV2D80).size = 3592 ∧
    (tagV2Script shared bank0 bank1 pub pad tagV2D80).size ≤ 3600 := by
  have h := tagV2Script_size_of_body shared bank0 bank1 pub pad tagV2D80 hs hb0 hb1 hpub hpad
    tagV2BodyD80_size
  exact ⟨h, by omega⟩

/-- Every `tags-88-v2` script has exact size `3,592 B <= 3,600 B`. -/
theorem tagV2Script_d88_size (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 16) :
    (tagV2Script shared bank0 bank1 pub pad tagV2D88).size = 3592 ∧
    (tagV2Script shared bank0 bank1 pub pad tagV2D88).size ≤ 3600 := by
  have h := tagV2Script_size_of_body shared bank0 bank1 pub pad tagV2D88 hs hb0 hb1 hpub hpad
    tagV2BodyD88_size
  exact ⟨h, by omega⟩

/-- Every test-length `tags-80-v2` script has exact size `3,592 B <= 3,600 B`. -/
theorem tagV2Script_dTest_size (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 16) :
    (tagV2Script shared bank0 bank1 pub pad tagV2DTest).size = 3592 ∧
    (tagV2Script shared bank0 bank1 pub pad tagV2DTest).size ≤ 3600 := by
  have h := tagV2Script_size_of_body shared bank0 bank1 pub pad tagV2DTest hs hb0 hb1 hpub hpad
    tagV2BodyDTest_size
  exact ⟨h, by omega⟩

/-! ### Exact byte-level decomposition (matching `src/proven.rs::tags_v2_script`) -/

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

private theorem encodePush_16_toList {b : ByteArray} (hb : b.size = 16) :
    (encodePush b).data.toList = 0x10 :: b.data.toList := by
  have he : encodePush b = ByteArray.mk #[0x10] ++ b := by simp [encodePush, hb]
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

/-- General byte-level decomposition matching `src/proven.rs::tags_v2_script`
for any window profile `limits` with verified constant body `body`. -/
theorem tagV2Script_bytes_of_body (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ) (body : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 16)
    (hbody : tagV2Body limits = body) :
    (tagV2Script shared bank0 bank1 pub pad limits).data.toList =
      (0x21 :: pub.data.toList ++ [OP_CHECKSIGVERIFY]) ++
      ([OP_IF] ++ ((List.finRange 41).reverse.map fun j => 0x14 :: (bank0 j).data.toList).flatten ++
       [OP_ELSE] ++ ((List.finRange 41).reverse.map fun j => 0x14 :: (bank1 j).data.toList).flatten ++
       [OP_ENDIF] ++ ((List.finRange 73).reverse.map fun j => 0x14 :: (shared j).data.toList).flatten) ++
      body.data.toList ++
      (0x10 :: pad.data.toList) := by
  unfold tagV2Script starOwnerPrefix tagV2DualBankPool dualBankIfElse
  rw [hbody, segwitPushComs_eq shared]
  simp only [ByteArray.data_append, Array.toList_append, encodePush_33_toList hpub,
    encodePush_16_toList hpad, pushComs_20_toList bank0 hb0, pushComs_20_toList bank1 hb1,
    pushComs_20_toList shared hs]

/-- Exact byte-level theorem for every production `tags-80-v2` script (282-byte `TAGS80V2_BODY`). -/
theorem tagV2Script_d80_bytes (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 16) :
    (tagV2Script shared bank0 bank1 pub pad tagV2D80).data.toList =
      (0x21 :: pub.data.toList ++ [OP_CHECKSIGVERIFY]) ++
      ([OP_IF] ++ ((List.finRange 41).reverse.map fun j => 0x14 :: (bank0 j).data.toList).flatten ++
       [OP_ELSE] ++ ((List.finRange 41).reverse.map fun j => 0x14 :: (bank1 j).data.toList).flatten ++
       [OP_ENDIF] ++ ((List.finRange 73).reverse.map fun j => 0x14 :: (shared j).data.toList).flatten) ++
      tagV2BodyD80Expected.data.toList ++
      (0x10 :: pad.data.toList) :=
  tagV2Script_bytes_of_body shared bank0 bank1 pub pad tagV2D80 tagV2BodyD80Expected
    hs hb0 hb1 hpub hpad tagV2BodyD80_eq

/-- Exact byte-level theorem for every `tags-88-v2` script (282-byte `tagV2BodyD88Expected`). -/
theorem tagV2Script_d88_bytes (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size = 33) (hpad : pad.size = 16) :
    (tagV2Script shared bank0 bank1 pub pad tagV2D88).data.toList =
      (0x21 :: pub.data.toList ++ [OP_CHECKSIGVERIFY]) ++
      ([OP_IF] ++ ((List.finRange 41).reverse.map fun j => 0x14 :: (bank0 j).data.toList).flatten ++
       [OP_ELSE] ++ ((List.finRange 41).reverse.map fun j => 0x14 :: (bank1 j).data.toList).flatten ++
       [OP_ENDIF] ++ ((List.finRange 73).reverse.map fun j => 0x14 :: (shared j).data.toList).flatten) ++
      tagV2BodyD88Expected.data.toList ++
      (0x10 :: pad.data.toList) :=
  tagV2Script_bytes_of_body shared bank0 bank1 pub pad tagV2D88 tagV2BodyD88Expected
    hs hb0 hb1 hpub hpad tagV2BodyD88_eq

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

theorem tagV2BodyD80_ops : countOpsScript (tagV2Body tagV2D80) = some 197 := by
  rw [tagV2BodyD80_eq]; decide +kernel

theorem tagV2BodyD88_ops : countOpsScript (tagV2Body tagV2D88) = some 197 := by
  rw [tagV2BodyD88_eq]; decide +kernel

theorem tagV2BodyDTest_ops : countOpsScript (tagV2Body tagV2DTest) = some 197 := by
  rw [tagV2BodyDTest_eq]; decide +kernel

/-- General consensus op-count theorem: any `tagV2Script` with a 197-op body has exact
consensus op count `201 <= MAX_OPS` (1 owner + 3 IF/ELSE/ENDIF + 197 body = 201). -/
theorem tagV2Script_ops_of_body (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (hbodyOps : countOpsScript (tagV2Body limits) = some 197) :
    countOpsScript (tagV2Script shared bank0 bank1 pub pad limits) = some 201 ∧
    201 ≤ MAX_OPS := by
  obtain ⟨opPub, -, hpPub⟩ := parseScript_encodePush hpub
  obtain ⟨opPad, -, hpPad⟩ := parseScript_encodePush hpad
  have hcheck : ∀ N (coms : Fin N → ByteArray), (∀ j, (coms j).size = 20) →
      ∀ b ∈ (List.finRange N).reverse.map coms, b.size ≤ MAX_PUSH := by
    intro N coms hcoms b hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    rw [hcoms]; decide
  obtain ⟨iB0, hpB0, hcB0, -⟩ := parse_pushes_zero_ops (hcheck 41 bank0 hb0)
  obtain ⟨iB1, hpB1, hcB1, -⟩ := parse_pushes_zero_ops (hcheck 41 bank1 hb1)
  obtain ⟨iSh, hpSh, hcSh, hlSh⟩ := parse_pushes_zero_ops (hcheck 73 shared hs)
  unfold countOpsScript at hbodyOps
  cases hpBody : parseScript (tagV2Body limits) with
  | none => simp [hpBody] at hbodyOps
  | some iBody =>
    simp only [hpBody, Option.map_some, Option.some.injEq] at hbodyOps
    have hpOwner : parseScript (starOwnerPrefix pub) =
        some [{ opcode := opPub, pushData := some pub, rawLen := (encodePush pub).size },
              opItem OP_CHECKSIGVERIFY] :=
      parse_append' hpPub (parse_ops [OP_CHECKSIGVERIFY] (by decide)) rfl
    have hpPool : parseScript (tagV2DualBankPool shared bank0 bank1) =
        some ((((([opItem OP_IF] ++ iB0) ++ [opItem OP_ELSE]) ++ iB1) ++ [opItem OP_ENDIF]) ++ iSh) := by
      unfold tagV2DualBankPool dualBankIfElse
      rw [segwitPushComs_eq shared]
      exact parseScript_append
        (parseScript_append
          (parseScript_append
            (parseScript_append
              (parseScript_append (parse_ops [OP_IF] (by decide)) hpB0)
              (parse_ops [OP_ELSE] (by decide)))
            hpB1)
          (parse_ops [OP_ENDIF] (by decide)))
        hpSh
    have hpFull : parseScript (tagV2Script shared bank0 bank1 pub pad limits) =
        some (([{ opcode := opPub, pushData := some pub, rawLen := (encodePush pub).size },
                opItem OP_CHECKSIGVERIFY] ++
              ((((([opItem OP_IF] ++ iB0) ++ [opItem OP_ELSE]) ++ iB1) ++ [opItem OP_ENDIF]) ++ iSh)) ++
              iBody ++
              [{ opcode := opPad, pushData := some pad, rawLen := (encodePush pad).size }]) := by
      unfold tagV2Script
      exact parseScript_append
        (parseScript_append (parseScript_append hpOwner hpPool) hpBody) hpPad
    have hShNe : (List.finRange 73).reverse.map shared ≠ [] := by
      intro h0
      have hlen := congrArg List.length h0
      simp only [List.length_map, List.length_reverse, List.length_finRange, List.length_nil] at hlen
      omega
    refine ⟨?_, by decide⟩
    unfold countOpsScript
    rw [hpFull, Option.map_some, Option.some.injEq]
    simp only [countOpsItemsAux_append, lastSmallAfter_append, hcB0, hcB1, hcSh, hlSh hShNe,
      hbodyOps]
    have howner : countOpsItemsAux
        [{ opcode := opPub, pushData := some pub, rawLen := (encodePush pub).size },
         opItem OP_CHECKSIGVERIFY] none = 1 := by
      simp [countOpsItemsAux, OP_CHECKSIGVERIFY, OP_CHECKMULTISIG, OP_CHECKMULTISIGVERIFY]
    have hif : ∀ s, countOpsItemsAux [opItem OP_IF] s = 1 := by
      intro s; simp [countOpsItemsAux, OP_IF, OP_CHECKMULTISIG, OP_CHECKMULTISIGVERIFY]
    have helse : ∀ s, countOpsItemsAux [opItem OP_ELSE] s = 1 := by
      intro s; simp [countOpsItemsAux, OP_ELSE, OP_CHECKMULTISIG, OP_CHECKMULTISIGVERIFY]
    have hendif : ∀ s, countOpsItemsAux [opItem OP_ENDIF] s = 1 := by
      intro s; simp [countOpsItemsAux, OP_ENDIF, OP_CHECKMULTISIG, OP_CHECKMULTISIGVERIFY]
    have hpad0 : ∀ s, countOpsItemsAux
        [{ opcode := opPad, pushData := some pad, rawLen := (encodePush pad).size }] s = 0 := by
      intro s; simp [countOpsItemsAux]
    rw [howner, hif, helse, hendif, hpad0]

/-- Production `tags-80-v2`: exact consensus op count `201 <= 201`. -/
theorem tagV2Script_d80_ops (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH) :
    countOpsScript (tagV2Script shared bank0 bank1 pub pad tagV2D80) = some 201 ∧
    201 ≤ MAX_OPS :=
  tagV2Script_ops_of_body shared bank0 bank1 pub pad tagV2D80 hs hb0 hb1 hpub hpad tagV2BodyD80_ops

/-- `tags-88-v2`: exact consensus op count `201 <= 201`. -/
theorem tagV2Script_d88_ops (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH) :
    countOpsScript (tagV2Script shared bank0 bank1 pub pad tagV2D88) = some 201 ∧
    201 ≤ MAX_OPS :=
  tagV2Script_ops_of_body shared bank0 bank1 pub pad tagV2D88 hs hb0 hb1 hpub hpad tagV2BodyD88_ops

/-- Test-length `tags-80-v2`: exact consensus op count `201 <= 201`. -/
theorem tagV2Script_dTest_ops (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH) :
    countOpsScript (tagV2Script shared bank0 bank1 pub pad tagV2DTest) = some 201 ∧
    201 ≤ MAX_OPS :=
  tagV2Script_ops_of_body shared bank0 bank1 pub pad tagV2DTest hs hb0 hb1 hpub hpad
    tagV2BodyDTest_ops

/-! ### Exact witness item count certificates (`49 <= 100`, payload `48 <= 100`) -/

theorem tagV2Witness_counts (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) (sc : ByteArray) :
    (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T).length = 48 ∧
    (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T).length ≤ 100 ∧
    (mkTagV2WireWitness ownerSig branchSel wNums tags Sigma B A T sc).length = 49 ∧
    (mkTagV2WireWitness ownerSig branchSel wNums tags Sigma B A T sc).length ≤ 100 := by
  have h48 := mkTagV2Witness_length ownerSig branchSel wNums tags Sigma B A T
  have h49 := mkTagV2WireWitness_length ownerSig branchSel wNums tags Sigma B A T sc
  exact ⟨h48, by omega, h49, by omega⟩

/-! ### Kernel-checked `[64..=73]` DER dead-zone exclusion for BOTH branches (`OP_IF` & `OP_ELSE`) -/

/-- `tags-80-v2` (`d = [59×5, 57, 58, 59]`): **0 dead-zone hits in `[64..=73]`** at every gate
`0..7` for BOTH Branch 0 (`OP_IF`, `true`) and Branch 1 (`OP_ELSE`, `false`). -/
theorem tagV2D80_deadZone_zero_hits :
    ∀ (branchIf : Bool) (i : Fin 8), tagV2GateDeadZoneHits tagV2D80 branchIf i = 0 := by
  decide

/-- Full gate/dead-zone audit for `tags-80-v2` on BOTH branches (`0` dead-zone hits, exact `B_i`
depth `= limits i`, even monotonic pool). -/
theorem tagV2D80_deadZone_audit :
    ∀ branchIf : Bool, tagV2DeadZoneFree tagV2D80 branchIf = true := by
  decide

/-- `tags-88-v2` (`d = [58, 59×4, 57, 58, 59]`): **0 dead-zone hits in `[64..=73]`** at every
gate `0..7` for BOTH Branch 0 (`OP_IF`) and Branch 1 (`OP_ELSE`). -/
theorem tagV2D88_deadZone_zero_hits :
    ∀ (branchIf : Bool) (i : Fin 8), tagV2GateDeadZoneHits tagV2D88 branchIf i = 0 := by
  decide

/-- Full gate/dead-zone audit for `tags-88-v2` on BOTH branches. -/
theorem tagV2D88_deadZone_audit :
    ∀ branchIf : Bool, tagV2DeadZoneFree tagV2D88 branchIf = true := by
  decide

/-- Test-length `tags-80-v2` (`d = [59×8]`): **0 dead-zone hits in `[64..=73]`** at every gate
`0..7` for BOTH branches. -/
theorem tagV2DTest_deadZone_zero_hits :
    ∀ (branchIf : Bool) (i : Fin 8), tagV2GateDeadZoneHits tagV2DTest branchIf i = 0 := by
  decide

/-- Full gate/dead-zone audit for test-length `tags-80-v2` on BOTH branches. -/
theorem tagV2DTest_deadZone_audit :
    ∀ branchIf : Bool, tagV2DeadZoneFree tagV2DTest branchIf = true := by
  decide

/-! ### SHA-256 BIP-143 preimage alignment certificates (`D_5` = 244 B, `D_8` = 180 B, both `mod 64 = 52`) -/

/-- Exact scriptCode tail lengths after `OP_CODESEPARATOR` 5 (`D_5`) and 8 (`D_8`) for both
`tags-80-v2` and `tags-88-v2`, proving BIP-143 preimage lengths `156 + 1 + 87 = 244` and
`156 + 1 + 23 = 180` both satisfy `pre_len % 64 = 52`. -/
theorem tagV2_d5_d8_alignment (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (hpad : pad.size = 16) :
    ((tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 ⟨5, by omega⟩).size = 87 ∧
     (156 + 1 + (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 ⟨5, by omega⟩).size) % 64 = 52) ∧
    ((tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 ⟨8, by omega⟩).size = 23 ∧
     (156 + 1 + (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 ⟨8, by omega⟩).size) % 64 = 52) ∧
    ((tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D88 ⟨5, by omega⟩).size = 87 ∧
     (156 + 1 + (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D88 ⟨5, by omega⟩).size) % 64 = 52) ∧
    ((tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D88 ⟨8, by omega⟩).size = 23 ∧
     (156 + 1 + (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D88 ⟨8, by omega⟩).size) % 64 = 52) := by
  have h5_80 : (tagV2GatesFrom tagV2D80 5).size = 64 := by decide +kernel
  have h5_88 : (tagV2GatesFrom tagV2D88 5).size = 64 := by decide +kernel
  have h8_80 : (tagV2GatesFrom tagV2D80 8).size = 0 := by decide +kernel
  have h8_88 : (tagV2GatesFrom tagV2D88 8).size = 0 := by decide +kernel
  have hhub : (starHub 1 12 3 pad).size = 23 := by
    rw [starHub_size, encodePush_size_16 hpad]; decide +kernel
  simp only [tagV2CodeAfterSep, show (5 : ℕ) ≠ 0 by omega, show (8 : ℕ) ≠ 0 by omega, ↓reduceIte,
    ByteArray.size_append, h5_80, h5_88, h8_80, h8_88, hhub]
  decide

end PQSB.Script.TagV2Certificates
