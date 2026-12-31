/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Exact SegWit v0 bytecode emitter and certificates for Lygos's RIPEMD-160-free `OP_HASH256` +
`OP_SHA256` single-bank 9-gate locks (`tags-79-h256-turbo` and `tags-87-h256`):

* Single-bank commitment pool: `84` `PUSH(32)`s (`C_83` down to `C_0`), zero branching.
* Asymmetric deferred post-tag `g = 5` schedule `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]`
  (`120` bytes) with **`m = 5` deferred-tag stack margin** (`Tag(4..0)` placed 5 slots deeper
  than the pool boundary, below `A(4..8)`), using `OP_HASH256` (`0xaa`) for the 9 openings and
  `OP_SHA256` (`0xa8`) for the 5 tags — zero `OP_HASH160` and zero `OP_RIPEMD160`.
* Parameterized star-topology `(D_i, D_9)` gates (`0..8`) shared verbatim with `Tag87Bytecode`,
  Hub `D_9` (`OP_15 OP_CHECKMULTISIGVERIFY 3× OP_CHECKSIGVERIFY`), and trailing 17-byte truthy
  pad (`PUSH(17)` = `18` bytes) — `3,111 B ≤ 3,600 B`, `201 ≤ 201` consensus ops.
* Kernel-checked byte-for-byte agreement with `TagsH256Certificates.body9 84`,
  `TagsH256Certificates.tags87H256BodyExpected` (`tags-87-h256`, `D = [58, 59×5, 58, 59, 58]`,
  SHA-256 `7b3543ef...`), and `tags79H256TurboBodyExpected` (`tags-79-h256-turbo`,
  SHA-256 `ea7d80d7...`).
-/
module

public import PQSB.Script.Tag87Certificates
public import PQSB.Script.TagsH256Certificates
-- Expose the conformance hasher for kernel reduction of `tagH256Body_d87_sha256` and `tagH256Body_d79_sha256`.
import all ScriptConformance.Hash
import all ScriptConformance.Hex
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Basic

@[expose] public section

namespace PQSB.Script

/-! ### Derived `OP_HASH256` (`SHA256(SHA256(b))`) -/

/-- Derived `OP_HASH256` (`SHA256(SHA256(b))`), matching Bitcoin Script `0xaa`. -/
def CryptoOps.hash256 (ops : CryptoOps) (b : ByteArray) : ByteArray :=
  ops.sha256 (ops.sha256 b)

theorem CryptoSpec.hash256_size {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q}
    {decodePt : ByteArray → Option E}
    (hspec : CryptoSpec ops C dig decodePt) (b : ByteArray) :
    (ops.hash256 b).size = 32 :=
  hspec.sha256_size (ops.sha256 b)

/-! ### Window profiles (`tags-79-h256-turbo` and `tags-87-h256`) -/

/-- Production `tags-79-h256-turbo` window profile `[58, 59, 59, 59, 59, 59, 58, 59, 59]`,
differing from `tag87D87` by one byte at gate 6 (`58` vs `57`). -/
def tag79TurboD : Fin 9 → ℕ := fun i =>
  match i.val with
  | 0 | 6 => 58
  | _ => 59

/-! ### `OP_HASH256` + `OP_SHA256` pick phase (`120` bytes, `m = 5` margin, zero RIPEMD-160) -/

/-- One opening commitment lookup: `OP_ROLL <d> OP_PICK OP_HASH256 OP_EQUALVERIFY`. -/
def tagH256OpenCheck (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ encodeSmallInt d ++
  ByteArray.mk #[OP_PICK, OP_HASH256, OP_EQUALVERIFY]

/-- One tag commitment lookup: `OP_ROLL <d> OP_ROLL OP_SHA256 OP_EQUALVERIFY`. -/
def tagH256TagCheck (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ encodeSmallInt d ++
  ByteArray.mk #[OP_ROLL, OP_SHA256, OP_EQUALVERIFY]

/-- Group 1 — `P2(0, 1)`: roll `Idx(0)` (`84`), `Idx(1)` (`85`), `2DUP`, open 1 (`125`),
open 0 (`122`), `SUB ABS` (deferred `ta = |w_0 - w_1|`). -/
def tagH256Group1 : ByteArray :=
  encodeSmallInt 84 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL, OP_2DUP] ++
  tagH256OpenCheck 125 ++ tagH256OpenCheck 122 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- Group 2 — `F3sf(2, 3, 4)`: roll `Idx(2..4)` (`83, 84, 85`), `3DUP`, open 4 (`126`),
open 3 (`123`), open 2 (`120`), `SUB ABS`, immediate `tag(0)` (`90`), deferred `tb = w_2`. -/
def tagH256Group2 : ByteArray :=
  encodeSmallInt 83 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 84 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL, OP_3DUP] ++
  tagH256OpenCheck 126 ++ tagH256OpenCheck 123 ++ tagH256OpenCheck 120 ++
  ByteArray.mk #[OP_SUB, OP_ABS] ++
  tagH256TagCheck 90

/-- Group 3 — `F21(5, 6, 7)`: roll `Idx(5..7)` (`80, 81, 82`), `3DUP`, open 7 (`125`),
open 6 (`121`), open 5 (`116`), immediate `tag(1)` (`85`), `SUB ABS` (deferred `tc = |w_5 - w_6|`). -/
def tagH256Group3 : ByteArray :=
  encodeSmallInt 80 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 81 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 82 ++ ByteArray.mk #[OP_ROLL, OP_3DUP] ++
  tagH256OpenCheck 125 ++ tagH256OpenCheck 121 ++ tagH256OpenCheck 116 ++
  tagH256TagCheck 85 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- Group 4 — `F1(8)`: roll `Idx(8)` (`77`), open 8 (`117`). -/
def tagH256Group4 : ByteArray :=
  encodeSmallInt 77 ++ ByteArray.mk #[OP_ROLL] ++ tagH256OpenCheck 117

/-- Deferred tags LIFO with `m = 5` margin: `tag(2)` (`80`), `tag(3)` (`78`), `tag(4)` (`76`). -/
def tagH256DeferredTags : ByteArray :=
  tagH256TagCheck 80 ++ tagH256TagCheck 78 ++ tagH256TagCheck 76

/-- Complete 120-byte `OP_HASH256` + `OP_SHA256` pick phase. -/
def tagH256PickPhase : ByteArray :=
  concatBytes [tagH256Group1, tagH256Group2, tagH256Group3, tagH256Group4, tagH256DeferredTags]

theorem tagH256PickPhase_size : tagH256PickPhase.size = 120 := by decide +kernel

theorem tagH256PickPhase_eq_pick9 :
    tagH256PickPhase = TagsH256Certificates.pick9 84 := by decide +kernel

/-! ### Full script, post-`OP_CODESEPARATOR` slices, and byte-exact certificates -/

/-- Complete constant body between the 84 `PUSH(32)` pool pushes and trailing `<pad>` (`286` bytes
for both `tag87H256D` and `tag79TurboD`). -/
def tagH256Body (limits : Fin 9 → ℕ) : ByteArray :=
  tagH256PickPhase ++ tag87GatesFrom limits 0 ++ tag87HubBody

/-- Exact SegWit v0 witness script for `tags-79-h256-turbo` and `tags-87-h256`
(`3,111 B`, `201` consensus ops, zero RIPEMD-160). -/
def tagH256Script (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) : ByteArray :=
  starOwnerPrefix pub ++ segwitPushComs coms ++ tagH256Body limits ++ encodePush pad

/-- Exact BIP-143 `scriptCode` slice of `tagH256Script` after the `k`-th `OP_CODESEPARATOR`. -/
def tagH256CodeAfterSep (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) (k : Fin 10) : ByteArray :=
  if k.val = 0 then
    tagH256Script coms pub pad limits
  else
    tag87GatesFrom limits k.val ++ starHub 0 15 3 pad

theorem tagH256CodeAfterSep_zero (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) :
    tagH256CodeAfterSep coms pub pad limits 0 = tagH256Script coms pub pad limits := by
  simp [tagH256CodeAfterSep]

theorem tagH256CodeAfterSep_last (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) :
    tagH256CodeAfterSep coms pub pad limits (Fin.last 9) = starHub 0 15 3 pad := by
  have hnil : tag87GatesFrom limits 9 = ByteArray.empty := by
    unfold tag87GatesFrom tag87GatesRange
    have hfilt : (List.finRange 9).filter (fun i => decide (9 ≤ i.val) && decide (i.val < 9)) = [] := by
      decide
    rw [hfilt]; rfl
  simp only [tagH256CodeAfterSep, Fin.val_last, show (9 : ℕ) ≠ 0 by omega, ↓reduceIte, hnil]
  apply byteArray_eq_of_data_eq; simp

/-- Byte offset of the first byte immediately after the `k`-th `OP_CODESEPARATOR` in
`tagH256Script`. Equals `tag87SepOffset` identically because `tagH256PickPhase.size = 120 =
tag87PickPhase.size`. -/
def tagH256SepOffset (coms : Fin 84 → ByteArray) (pub : ByteArray)
    (limits : Fin 9 → ℕ) (k : Fin 10) : ℕ :=
  if k.val = 0 then 0
  else
    (starOwnerPrefix pub).size +
    (segwitPushComs coms).size +
    tagH256PickPhase.size +
    (tag87GatesRange limits 0 k.val).size

theorem tagH256SepOffset_eq_tag87SepOffset (coms : Fin 84 → ByteArray) (pub : ByteArray)
    (limits : Fin 9 → ℕ) (k : Fin 10) :
    tagH256SepOffset coms pub limits k = tag87SepOffset coms pub limits k := by
  unfold tagH256SepOffset tag87SepOffset
  rw [tagH256PickPhase_size, Tag87Certificates.tag87PickPhase_size]

private theorem tag87GatesFrom_split_at_h256 (limits : Fin 9 → ℕ) (k : ℕ) (hk : k ≤ 9) :
    tag87GatesFrom limits 0 = tag87GatesRange limits 0 k ++ tag87GatesFrom limits k := by
  unfold tag87GatesFrom tag87GatesRange
  rw [← concatBytes_append, ← List.map_append]
  congr 2
  have hall : ∀ m ≤ 9,
      (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 9)) =
        (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < m)) ++
        (List.finRange 9).filter (fun i => decide (m ≤ i.val) && decide (i.val < 9)) := by
    decide
  exact hall k hk

/-- Extracting `tagH256Script` starting at `tagH256SepOffset ... k` yields
`tagH256CodeAfterSep ... k`. -/
theorem tagH256Script_extract_sep (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) (k : Fin 10) :
    (tagH256Script coms pub pad limits).extract
        (tagH256SepOffset coms pub limits k)
        (tagH256Script coms pub pad limits).size =
      tagH256CodeAfterSep coms pub pad limits k := by
  by_cases h0 : k.val = 0
  · simp [tagH256SepOffset, tagH256CodeAfterSep, h0]
  · have hk9 : k.val ≤ 9 := by omega
    have hsplit : tagH256Script coms pub pad limits =
        (starOwnerPrefix pub ++ segwitPushComs coms ++ tagH256PickPhase ++
          tag87GatesRange limits 0 k.val) ++
        (tag87GatesFrom limits k.val ++ starHub 0 15 3 pad) := by
      unfold tagH256Script tagH256Body
      rw [tag87GatesFrom_split_at_h256 limits k.val hk9]
      rw [← tag87HubBody_append_pad pad]
      apply byteArray_eq_of_data_eq
      simp [ByteArray.data_append]
    have hpref_sz :
        (starOwnerPrefix pub ++ segwitPushComs coms ++ tagH256PickPhase ++
          tag87GatesRange limits 0 k.val).size =
        tagH256SepOffset coms pub limits k := by
      simp only [tagH256SepOffset, h0, ↓reduceIte, ByteArray.size_append]
    rw [tagH256CodeAfterSep, ite_eq_right h0, ← hpref_sz]
    conv_lhs => rw [hsplit]
    exact byteArray_extract_suffix_append _ _

/-! ### Byte-for-byte agreement with `TagsH256Certificates` and fixed body certificates -/

/-- Exact 286-byte constant body for `tags-79-h256-turbo` (`d = [58, 59×5, 58, 59×2]`,
zero RIPEMD-160, SHA-256 `ea7d80d75aadb8d3d475c3faf236554a221dbe5085773e52d4252d2ff0bdeb0c`). -/
def tags79H256TurboBodyExpected : ByteArray := ByteArray.mk #[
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
  0x01, 0x26, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x17, 0x79, 0xad, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0xab, 0x5f, 0xaf, 0xad, 0xad, 0xad
]

/-- Exact byte-for-byte equality of `tagH256Body tag87H256D` with
`TagsH256Certificates.body9 84 tag87H256D`. -/
theorem tagH256Body_d87_eq_body9 :
    tagH256Body tag87H256D = TagsH256Certificates.body9 84 tag87H256D := by decide +kernel

/-- Exact byte-for-byte equality of `tagH256Body tag87H256D` with
`TagsH256Certificates.tags87H256BodyExpected` (Rust `tags-87-h256` fixture). -/
theorem tagH256Body_d87_eq_expected :
    tagH256Body tag87H256D = TagsH256Certificates.tags87H256BodyExpected := by
  rw [tagH256Body_d87_eq_body9, TagsH256Certificates.tags87H256Body_eq]

set_option maxHeartbeats 20000000 in
/-- Kernel-checked SHA-256 digest of `tagH256Body tag87H256D` (`7b3543ef...`). -/
theorem tagH256Body_d87_sha256 :
    ScriptConformance.Hash.sha256 (tagH256Body tag87H256D) = ByteArray.mk #[
      0x7b, 0x35, 0x43, 0xef, 0x99, 0x9f, 0x08, 0x58, 0x3c, 0x15, 0x19, 0xce, 0xa2, 0x8e, 0x79, 0x4b,
      0x0b, 0x58, 0x4c, 0x56, 0xa3, 0xcc, 0xd8, 0xca, 0xe2, 0xae, 0xf5, 0x61, 0x8d, 0x97, 0xef, 0xf5] := by
  rw [tagH256Body_d87_eq_expected]
  decide +kernel

/-- Exact byte-for-byte equality of `tagH256Body tag79TurboD` with
`TagsH256Certificates.body9 84 tag79TurboD`. -/
theorem tagH256Body_d79_eq_body9 :
    tagH256Body tag79TurboD = TagsH256Certificates.body9 84 tag79TurboD := by decide +kernel

/-- Exact byte-for-byte equality of `tagH256Body tag79TurboD` with `tags79H256TurboBodyExpected`
(Rust `tags-79-h256-turbo` fixture). -/
theorem tagH256Body_d79_eq_expected :
    tagH256Body tag79TurboD = tags79H256TurboBodyExpected := by decide +kernel

set_option maxHeartbeats 20000000 in
/-- Kernel-checked SHA-256 digest of `tagH256Body tag79TurboD` (`ea7d80d7...`). -/
theorem tagH256Body_d79_sha256 :
    ScriptConformance.Hash.sha256 (tagH256Body tag79TurboD) = ByteArray.mk #[
      0xea, 0x7d, 0x80, 0xd7, 0x5a, 0xad, 0xb8, 0xd3, 0xd4, 0x75, 0xc3, 0xfa, 0xf2, 0x36, 0x55, 0x4a,
      0x22, 0x1d, 0xbe, 0x50, 0x85, 0x77, 0x3e, 0x52, 0xd4, 0x25, 0x2d, 0x2f, 0xf0, 0xbd, 0xeb, 0x0c] := by
  rw [tagH256Body_d79_eq_expected]
  decide +kernel

/-- Exact equality of the full `tagH256Script` for `tags-87-h256` with
`TagsH256Certificates.script`. -/
theorem tagH256Script_d87_eq_certScript (coms : Fin 84 → ByteArray) (pub pad : ByteArray) :
    tagH256Script coms pub pad tag87H256D =
      TagsH256Certificates.script coms pub (TagsH256Certificates.body9 84 tag87H256D) pad := by
  unfold tagH256Script TagsH256Certificates.script
  rw [tagH256Body_d87_eq_body9]

/-- Exact equality of the full `tagH256Script` for `tags-79-h256-turbo` with
`TagsH256Certificates.script`. -/
theorem tagH256Script_d79_eq_certScript (coms : Fin 84 → ByteArray) (pub pad : ByteArray) :
    tagH256Script coms pub pad tag79TurboD =
      TagsH256Certificates.script coms pub (TagsH256Certificates.body9 84 tag79TurboD) pad := by
  unfold tagH256Script TagsH256Certificates.script
  rw [tagH256Body_d79_eq_body9]

theorem tagH256Body_d87_audit :
    (tagH256Body tag87H256D).size = 286 ∧ TagsH256Certificates.Certified (tagH256Body tag87H256D) 200 := by
  rw [tagH256Body_d87_eq_body9]
  exact TagsH256Certificates.tags87H256Body_audit

theorem tagH256Body_d79_audit :
    (tagH256Body tag79TurboD).size = 286 ∧ TagsH256Certificates.Certified (tagH256Body tag79TurboD) 200 := by
  rw [tagH256Body_d79_eq_expected]
  decide +kernel

/-! ### Script size (`3,111 B ≤ 3,600 B`), consensus op-count (`201 ≤ 201`), and `NoRipemd` -/

/-- Exact script size certificate (`3,111 B ≤ 3,600 B`) and consensus op count (`201 ≤ 201`) for
`tags-87-h256`. -/
theorem tagH256Script_d87_cert (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33) (hpad : pad.size = 17) :
    (tagH256Script coms pub pad tag87H256D).size = 3111 ∧
    (tagH256Script coms pub pad tag87H256D).size ≤ 3600 ∧
    countOpsScript (tagH256Script coms pub pad tag87H256D) = some 201 ∧
    201 ≤ MAX_OPS ∧
    TagsH256Certificates.NoRipemd (tagH256Script coms pub pad tag87H256D) := by
  rw [tagH256Script_d87_eq_certScript]
  have h := TagsH256Certificates.tags87H256_script false hc hpub hpad
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨h.2.1, by rw [h.2.1]; decide, h.2.2.spec.1, by decide, h.2.2.noRipemd⟩

/-- Exact script size certificate (`3,111 B ≤ 3,600 B`) and consensus op count (`201 ≤ 201`) for
`tags-79-h256-turbo`. -/
theorem tagH256Script_d79_cert (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33) (hpad : pad.size = 17) :
    (tagH256Script coms pub pad tag79TurboD).size = 3111 ∧
    (tagH256Script coms pub pad tag79TurboD).size ≤ 3600 ∧
    countOpsScript (tagH256Script coms pub pad tag79TurboD) = some 201 ∧
    201 ≤ MAX_OPS ∧
    TagsH256Certificates.NoRipemd (tagH256Script coms pub pad tag79TurboD) := by
  obtain ⟨-, hsize, hcert⟩ := TagsH256Certificates.script_certificate hc hpub (pad := pad)
    ⟨by omega, by omega⟩ tagH256Body_d79_eq_expected tagH256Body_d79_audit
  rw [hpad] at hsize
  change (tagH256Script coms pub pad tag79TurboD).size = 3111 at hsize
  change TagsH256Certificates.Certified (tagH256Script coms pub pad tag79TurboD) 201 at hcert
  exact ⟨hsize, by rw [hsize]; decide, hcert.spec.1, by decide, hcert.noRipemd⟩

/-- **Zero RIPEMD-160 / HASH160 certificate (`tagH256_noRipemd`):** for ANY byte-valued window
profile `limits : Fin 9 → ℕ` with even `tag87GatePool limits 0 ≤ 70`, the entire `tagH256Script`
parses cleanly and contains zero `OP_HASH160` (`0xa9`) and zero `OP_RIPEMD160` (`0xa6`) opcodes. -/
theorem tagH256_noRipemd {coms : Fin 84 → ByteArray} {pub pad : ByteArray}
    {limits : Fin 9 → ℕ}
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33) (hpad : pad.size ≤ MAX_PUSH)
    (hlim : ∀ i : Fin 9, limits i ≤ 255)
    (hpool0 : tag87GatePool limits 0 ≤ 70 ∧ tag87GatePool limits 0 % 2 = 0) :
    TagsH256Certificates.NoRipemd (tagH256Script coms pub pad limits) := by
  have hbody_eq : tagH256Body limits = TagsH256Certificates.body9 84 limits := by
    unfold tagH256Body TagsH256Certificates.body9 TagsH256Certificates.nineStars
    rw [tagH256PickPhase_eq_pick9]
    have hsplit : tag87GatesFrom limits 0 = tag87GateSegment limits 0 ++ tag87GatesFrom limits 1 := by
      unfold tag87GatesFrom tag87GatesRange
      have hf : (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 9)) =
          0 :: (List.finRange 9).filter (fun i => decide (1 ≤ i.val) && decide (i.val < 9)) := by
        decide
      rw [hf, List.map_cons, concatBytes_cons]
    have hdrops : segwitDropPool (2 * tag87GateDrops limits 0) =
        TagsH256Certificates.drops (84 - 14 - tag87GatePool limits 0) := by
      have h2 : 2 * tag87GateDrops limits 0 = 70 - tag87GatePool limits 0 := by
        unfold tag87GateDrops tag87GatePrevPool
        simp only [Fin.val_zero, ↓reduceDIte]
        omega
      have hev : (70 - tag87GatePool limits 0) % 2 = 0 := by omega
      rw [h2]
      unfold segwitDropPool TagsH256Certificates.drops
      have h84 : 84 - 14 - tag87GatePool limits 0 = 70 - tag87GatePool limits 0 := rfl
      rw [h84, hev]
      simp [Array.replicate_zero]
    rw [hsplit]
    unfold tag87GateSegment
    simp only [Fin.val_zero, show (0 : ℕ) < 8 by decide, ↓reduceIte, hdrops]
    apply byteArray_eq_of_data_eq
    simp [ByteArray.data_append, List.append_assoc]
  have hbody_nr : TagsH256Certificates.NoRipemd (tagH256Body limits) := by
    rw [hbody_eq]
    exact TagsH256Certificates.body9_noRipemd hlim
  exact (((TagsH256Certificates.certifiedOwner hpub).append
    (TagsH256Certificates.certifiedPool hc)).noRipemd.append hbody_nr).append
    (TagsH256Certificates.certifiedPush hpad).noRipemd

/-! ### Dead-zone exclusion, `m = 5` deferred-tag stack margin, and `D_6`/`D_9` alignment -/

/-- `tags-79-h256-turbo` (`d = [58, 59×5, 58, 59, 59]`): **0 dead-zone hits in `[64..=73]`** at
every gate `0..8`. -/
theorem tag79TurboD_deadZone_zero_hits :
    ∀ i : Fin 9, tag87GateDeadZoneHits tag79TurboD i = 0 := by decide

/-- Full gate/dead-zone audit for `tags-79-h256-turbo`. -/
theorem tag79TurboD_deadZone_audit : tag87DeadZoneFree tag79TurboD = true := by decide

/-- `tags-87-h256` (`d = [58, 59×5, 58, 59, 58]`): **0 dead-zone hits in `[64..=73]`** at
every gate `0..8`. -/
theorem tag87H256D_deadZone_zero_hits :
    ∀ i : Fin 9, tag87GateDeadZoneHits tag87H256D i = 0 := by decide

/-- Full gate/dead-zone audit for `tags-87-h256`. -/
theorem tag87H256D_deadZone_audit : tag87DeadZoneFree tag87H256D = true := by decide

/-- **Operational `m = 5` pool-isolation theorem for `tagH256`:** on ANY stack of shape
`rolled :: topRest ++ poolCur ++ belowCur` where `topRest.length = tag87TagCheckTop k - 1` and
`poolCur.length ≤ tag87TagCheckPoolAfter k + 1 + k.val`, executing
`<tag87TagCheckDepth k> OP_ROLL` ALWAYS extracts an item strictly from `belowCur` and leaves
`poolCur` completely untouched. -/
theorem tagH256_fixed_tag_roll_never_touches_pool {ops : CryptoOps} {ver : SigVersion}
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
        (n + 1) (pc + (encodeSmallInt (tag87TagCheckDepth k)).size + 1) pb :=
  Tag87Certificates.tag87_fixed_tag_roll_never_touches_pool k htop hpool hrun

/-- Exact BIP-143 `D_6` (`244 B`) and `D_9` (`180 B`) SHA-256 preimage alignment (`% 64 = 52`)
for both `tags-87-h256` (`tag87H256D`) and `tags-79-h256-turbo` (`tag79TurboD`). -/
theorem tagH256_d6_d9_alignment (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hpad : pad.size = 17) (limits : Fin 9 → ℕ)
    (hlim : limits = tag87H256D ∨ limits = tag79TurboD) :
    ((tagH256CodeAfterSep coms pub pad limits ⟨6, by omega⟩).size = 87 ∧
     156 + 1 + (tagH256CodeAfterSep coms pub pad limits ⟨6, by omega⟩).size = 244 ∧
     (156 + 1 + (tagH256CodeAfterSep coms pub pad limits ⟨6, by omega⟩).size) % 64 = 52) ∧
    ((tagH256CodeAfterSep coms pub pad limits ⟨9, by omega⟩).size = 23 ∧
     156 + 1 + (tagH256CodeAfterSep coms pub pad limits ⟨9, by omega⟩).size = 180 ∧
     (156 + 1 + (tagH256CodeAfterSep coms pub pad limits ⟨9, by omega⟩).size) % 64 = 52) := by
  have h6 : (tag87GatesFrom limits 6).size = 64 := by rcases hlim with rfl | rfl <;> decide +kernel
  have h9 : (tag87GatesFrom limits 9).size = 0 := by rcases hlim with rfl | rfl <;> decide +kernel
  have hhub : (starHub 0 15 3 pad).size = 23 := by
    rw [starHub_size, Tag87Certificates.encodePush_size_17 hpad]; decide +kernel
  simp only [tagH256CodeAfterSep, show (6 : ℕ) ≠ 0 by omega, show (9 : ℕ) ≠ 0 by omega, ↓reduceIte,
    ByteArray.size_append, h6, h9, hhub]
  decide

end PQSB.Script
