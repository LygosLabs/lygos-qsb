/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Unconditional top-level theorems for Lygos's RIPEMD-160-free `OP_HASH256` + `OP_SHA256`
single-bank 9-gate locks (**`tags-79-h256-turbo`** and **`tags-87-h256`**,
`PQSB.Script.tagH256Script`), wiring together `PQSB.Script.TagH256Pick` (`tagH256_pick_sound`,
`tagH256_pick_run`), `PQSB.Script.StarCrossKey`, and `PQSB.Script.TagH256Soundness` with zero
remaining pick-phase hypotheses.

## End-to-End Chain Proved Here

* **Bytecode, stack-margin & RIPEMD-160-free guarantees (`PQSB.Script.TagH256Bytecode`):**
  1. `tagH256_fixed_tag_roll_never_touches_pool`: `m = 5` deferred-tag stack margin.
  2. `tagH256_noRipemd`: zero `OP_RIPEMD160` (`0xa6`) and zero `OP_HASH160` (`0xa9`) opcodes.
  3. Exact byte-for-byte agreement with `TagsH256Certificates.body9 84`,
     `TagsH256Certificates.tags87H256BodyExpected`, and `tags79H256TurboBodyExpected`
     (`3,111 B ≤ 3,600 B`, `201 ≤ 201` consensus ops, `D_6 = 244 B`, `D_9 = 180 B`).
* **Soundness extraction:**
  1. `tagH256_accept_extract`: any witness `w` accepted by `evalSegwitV0` on
     `tagH256Script coms pub pad limits` (under `CryptoSpec`, with zero hash-collision or
     preimage assumptions) yields `c : Tag87Cert` satisfying `TagH256Extracted` (`w.length = 53`,
     owner ECDSA check at `D_0`, `Tag87Accepts 84`, 32-byte `OP_HASH256` opening checks, 32-byte
     `OP_SHA256` tag checks, `OP_15 CMSV + 3× CSV` Hub at `D_9` with `CLEANSTACK`, and all 9
     `OP_SIZE OP_PICK` star-gate checks at `D_0..D_8` with DER dead-zone `[64..=73]` excluded).
  2. `tagsH256_accept_event_subset_of_binding`, `tagsH256_matched_event_subset_of_binding`, and
     `tagsH256_context_accept_event_subset`.
* **Production `tags-79-h256-turbo` secp256k1 density bounds (`d = [58, 59×5, 58, 59×2]`):**
  1. `tags79H256Turbo_forgery_matched_script`: exact matched-key star density bound
     `α^1000 * 2^78994 < 1` (`α < 2^(-78.994)`).
  2. `tags79H256Turbo_forgery_script` and `tags79H256Turbo_forgery_of_context`: **unconditional**
     over ALL 18 pubkeys `{A_0..8, B_0..8}` at every gate and ALL 256 sighash bytes:
     `α^1000 * 2^78854 < 1` (`α < 2^(-78.854)`).
* **Production `tags-87-h256` secp256k1 density bounds (`d = [58, 59×5, 58, 59, 58]`):**
  1. `tags87H256_forgery_87_matched_script`: exact matched-key star density bound
     `α^1000 * 2^86850 < 1` (`α < 2^(-86.850)`).
  2. `tags87H256_forgery_87_script` and `tags87H256_forgery_87_of_context`: **unconditional**
     over ALL 18 pubkeys `{A_0..8, B_0..8}` at every gate and ALL 256 sighash bytes:
     `α^1000 * 2^86843 < 1` (`α < 2^(-86.843)`).
* **Wire-witness completeness (`54` wire items = `53` payload `≤ 80` B + `3,111 B` `witnessScript`):**
  1. `tagsH256_complete_generic`,
  2. `tags79H256Turbo_complete`, `tags79H256Turbo_complete_wire`,
  3. `tags87H256_complete`, `tags87H256_complete_wire`.
-/
module

public import PQSB.Script.TagH256Pick
public import PQSB.Script.TagH256Soundness
public import PQSB.Script.TagH256Obligations

@[expose] public section

set_option linter.concreteInstances false

namespace PQSB.Script

/-! ## Soundness Extraction & Event Inclusions -/

section SoundnessH256

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- Unconditional Layer 1 extraction for `tagH256Script`: any witness accepted by `evalSegwitV0`
on `tagH256Script coms pub pad limits` under `CryptoSpec` yields `c : Tag87Cert` satisfying
`TagH256Extracted` (with 32-byte `OP_HASH256`/`OP_SHA256` checks and DER dead-zone `[64..=73]`
excluded at every gate). -/
theorem tagH256_accept_extract
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (w : List ByteArray)
    (hacc : evalSegwitV0 ops (tagH256Script coms pub pad limits) w = true) :
    ∃ c : Tag87Cert, TagH256Extracted ops C dig decodePt coms pub pad limits w c :=
  tagH256_accept_extract_of_pick tagH256_pick_sound ops C dig decodePt hspec coms pub pad limits
    hc hpub hpad hlim hdz w hacc

open scoped Classical in
/-- Unconditional event inclusion for `TagH256BindingRun` into `Star87AllKeysEvent`. -/
theorem tagsH256_accept_event_subset_of_binding
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        TagH256BindingRun C coms pub pad limits G Tg sPool yHub yGate z) ⊆
      Finset.univ.filter (Star87AllKeysEvent C limits sPool yHub yGate G Tg) :=
  tagH256_accept_event_subset_of_binding tagH256_pick_sound C coms pub pad limits
    hc hpub hpad hlim hdz G Tg hGcard sPool yHub yGate

open scoped Classical in
/-- Unconditional event inclusion for `TagH256MatchedBindingRun` into the matched-key star event. -/
theorem tagsH256_matched_event_subset_of_binding
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        TagH256MatchedBindingRun C coms pub pad limits G Tg sPool yHub yGate z) ⊆
      Finset.univ.filter fun z : Fin 10 → ZMod q =>
        ∃ f : Fin 9 → Fin 84, ∃ g : Fin 5 → Fin 84,
          PQSB.IsTag87Arrangement 84 G Tg f g ∧
          ∀ i : Fin 9, PQSB.RelaxedAccepts C (limits i) (sPool (f i)) yHub (yGate i)
            (z (Fin.last 9)) (z i.castSucc) :=
  tagH256_matched_event_subset_of_binding tagH256_pick_sound C coms pub pad limits
    hc hpub hpad hlim hdz G Tg hGcard sPool yHub yGate

open scoped Classical in
/-- Unconditional event inclusion for every accepting witness in a fixed context family outside
`Bad` into `Star87AllKeysEvent`. -/
theorem tagsH256_context_accept_event_subset
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (opsOf : (Fin 10 → ZMod q) → CryptoOps)
    (digOf : (Fin 10 → ZMod q) → SigVersion → ByteArray → Fin 256 → ZMod q)
    (decOf : (Fin 10 → ZMod q) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 10),
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad limits k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod q) → Prop)
    (hbad : ∀ z w c,
      TagH256Extracted (opsOf z) C (digOf z) (decOf z) coms pub pad limits w c →
      Tag87OpeningBound C G Tg sPool w c ∨ Bad z) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        (∃ w, evalSegwitV0 (opsOf z) (tagH256Script coms pub pad limits) w = true) ∧
          ¬ Bad z) ⊆
      Finset.univ.filter (Star87AllKeysEvent C limits sPool yHub yGate G Tg) :=
  tagH256_context_accept_event_subset tagH256_pick_sound C coms pub pad limits
    hc hpub hpad hlim hdz G Tg hGcard sPool yHub yGate
    opsOf digOf decOf hspec hz hyHub hyGate Bad hbad

end SoundnessH256

/-! ## Production `tags-79-h256-turbo` and `tags-87-h256` Density Bounds -/

section SecpH256Main

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- Unconditional matched-key star-topology density bound for `tags-79-h256-turbo`:
`α^1000 * 2^78994 < 1` (`α < 2^(-78.994)`). -/
theorem tags79H256Turbo_forgery_matched_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256MatchedBindingRun C coms pub pad tag79TurboD G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78994 < 1 :=
  tags79H256Turbo_forgery_matched_of_pick tagH256_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool yHub yGate

open scoped Classical in
/-- **Unconditional top-level script security theorem for `tags-79-h256-turbo`** (covering ALL
18 pubkeys `{A_0..8, B_0..8}` at every gate and ALL 256 sighash bytes, `μ ≤ 1`, distinct low-S
scalars, distinct non-`0x01` hub/gate digests):
`α^1000 * 2^78854 < 1` (`α < 2^(-78.854)`). -/
theorem tags79H256Turbo_forgery_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256BindingRun C coms pub pad tag79TurboD G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78854 < 1 :=
  tags79H256Turbo_forgery_of_pick tagH256_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff

open scoped Classical in
/-- Unconditional top-level script security theorem for `tags-79-h256-turbo` over a fixed context
family outside `Bad`: `α^1000 * 2^78854 < 1` (`α < 2^(-78.854)`). -/
theorem tags79H256Turbo_forgery_of_context
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (opsOf : (Fin 10 → ZMod PQSB.secpQ) → CryptoOps)
    (digOf : (Fin 10 → ZMod PQSB.secpQ) → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decOf : (Fin 10 → ZMod PQSB.secpQ) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 10),
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag79TurboD k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag79TurboD (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag79TurboD i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      TagH256Extracted (opsOf z) C (digOf z) (decOf z) coms pub pad tag79TurboD w c →
      Tag87OpeningBound C G Tg sPool w c ∨ Bad z) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tagH256Script coms pub pad tag79TurboD) w = true) ∧
          ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78854 < 1 :=
  tags79H256Turbo_forgery_of_context_of_pick tagH256_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff
    opsOf digOf decOf hspec hz hyHub hyGate Bad hbad

open scoped Classical in
/-- Unconditional matched-key star-topology density bound for `tags-87-h256`:
`α^1000 * 2^86850 < 1` (`α < 2^(-86.850)`). -/
theorem tags87H256_forgery_87_matched_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256MatchedBindingRun C coms pub pad tag87H256D G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86850 < 1 :=
  tags87H256_forgery_87_matched_of_pick tagH256_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool yHub yGate

open scoped Classical in
/-- **Unconditional top-level script security theorem for `tags-87-h256`** (covering ALL 18
pubkeys `{A_0..8, B_0..8}` at every gate and ALL 256 sighash bytes, `μ ≤ 1`, distinct low-S
scalars, distinct non-`0x01` hub/gate digests):
`α^1000 * 2^86843 < 1` (`α < 2^(-86.843)`). -/
theorem tags87H256_forgery_87_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256BindingRun C coms pub pad tag87H256D G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86843 < 1 :=
  tags87H256_forgery_87_of_pick tagH256_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff

open scoped Classical in
/-- Unconditional top-level script security theorem for `tags-87-h256` over a fixed context
family outside `Bad`: `α^1000 * 2^86843 < 1` (`α < 2^(-86.843)`). -/
theorem tags87H256_forgery_87_of_context
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (opsOf : (Fin 10 → ZMod PQSB.secpQ) → CryptoOps)
    (digOf : (Fin 10 → ZMod PQSB.secpQ) → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decOf : (Fin 10 → ZMod PQSB.secpQ) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 10),
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag87H256D k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag87H256D (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag87H256D i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      TagH256Extracted (opsOf z) C (digOf z) (decOf z) coms pub pad tag87H256D w c →
      Tag87OpeningBound C G Tg sPool w c ∨ Bad z) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tagH256Script coms pub pad tag87H256D) w = true) ∧
          ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86843 < 1 :=
  tags87H256_forgery_87_of_context_of_pick tagH256_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff
    opsOf digOf decOf hspec hz hyHub hyGate Bad hbad

open scoped Classical in
/-- **RO-averaged top-level script security theorem for `tags-79-h256-turbo`** (ALL 18 pubkeys,
ALL 256 sighash bytes, ZERO `hdiff` hypothesis): `α < 2^(-78.9994)` (`α^1000 * 2^78999 < 1`
and `α^10000 * 2^789994 < 1`). -/
theorem tags79H256Turbo_forgery_ro_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) :
    let α : ℚ := ((Finset.univ.filter (TagH256ROBindingRun C coms pub pad tag79TurboD
        G Tg sPool yHub)).card : ℚ) /
      ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9)
    α ^ 1000 * 2 ^ 78999 < 1 ∧ α ^ 10000 * 2 ^ 789994 < 1 :=
  tags79H256Turbo_forgery_ro_of_pick tagH256_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub

open scoped Classical in
/-- **RO-averaged top-level script security theorem for `tags-87-h256`** (ALL 18 pubkeys,
ALL 256 sighash bytes, ZERO `hdiff` hypothesis): `α < 2^(-86.9993)` (`α^1000 * 2^86999 < 1`
and `α^10000 * 2^869993 < 1`). -/
theorem tags87H256_forgery_87_ro_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) :
    let α : ℚ := ((Finset.univ.filter (TagH256ROBindingRun C coms pub pad tag87H256D
        G Tg sPool yHub)).card : ℚ) /
      ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9)
    α ^ 1000 * 2 ^ 86999 < 1 ∧ α ^ 10000 * 2 ^ 869993 < 1 :=
  tags87H256_forgery_87_ro_of_pick tagH256_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub

end SecpH256Main

/-! ## Wire-Witness Completeness (`54` wire items, `3,111 B` script, zero RIPEMD-160) -/

/-- Unconditional generic completeness for `tagH256Script`. -/
theorem tagsH256_complete_generic
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hpadTrue : castToBool pad = true)
    (hlim : Tag87LimitsValid limits)
    (hscript : (tagH256Script coms pub pad limits).size ≤ MAX_SCRIPT)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hpush : ownerSig.size ≤ MAX_PUSH ∧
      (∀ i, (Sigma i).size ≤ MAX_PUSH ∧ (B i).size ≤ MAX_PUSH ∧
        (A i).size ≤ MAX_PUSH ∧ (T i).size ≤ MAX_PUSH) ∧
      (∀ k, (tags k).size ≤ MAX_PUSH))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep coms pub pad limits 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tagH256Script coms pub pad limits) coms pub limits
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tagH256Script coms pub pad limits) coms pub limits
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    evalSegwitV0 ops (tagH256Script coms pub pad limits)
      (mkTag87Witness ownerSig wNums tags Sigma B A T) = true :=
  tagH256_complete_generic_of_pickRun tagH256_pick_run ops coms pub pad limits
    hc hpub hpad hpadTrue hlim hscript es ts wNums rest hrun ownerSig tags Sigma B A T
    hS hT hpush hown hgates hhub

/-- Unconditional completeness for `tags-79-h256-turbo` (`3,111 B` script, `53` payload items). -/
theorem tags79H256Turbo_complete
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag79TurboD i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep coms pub pad tag79TurboD 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tagH256Script coms pub pad tag79TurboD) coms pub tag79TurboD
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tagH256Script coms pub pad tag79TurboD) coms pub tag79TurboD
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let w := mkTag87Witness ownerSig wNums tags Sigma B A T
    evalSegwitV0 ops (tagH256Script coms pub pad tag79TurboD) w = true ∧
    w.length = 53 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tagH256Script coms pub pad tag79TurboD).size = 3111 :=
  tags79H256Turbo_complete_of_pickRun tagH256_pick_run ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

/-- Unconditional wire-witness completeness for `tags-79-h256-turbo` (`54` wire items = `53`
payload `≤ 80` B + `3,111 B` `witnessScript`). -/
theorem tags79H256Turbo_complete_wire
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag79TurboD i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep coms pub pad tag79TurboD 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tagH256Script coms pub pad tag79TurboD) coms pub tag79TurboD
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tagH256Script coms pub pad tag79TurboD) coms pub tag79TurboD
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let sc := tagH256Script coms pub pad tag79TurboD
    let wire := mkTag87WireWitness ownerSig wNums tags Sigma B A T sc
    wire.length = 54 ∧
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    wire.dropLast.reverse.length = 53 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 3111 :=
  tags79H256Turbo_complete_wire_of_pickRun tagH256_pick_run ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

/-- Unconditional completeness for `tags-87-h256` (`3,111 B` script, `53` payload items). -/
theorem tags87H256_complete
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag87H256D i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep coms pub pad tag87H256D 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tagH256Script coms pub pad tag87H256D) coms pub tag87H256D
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tagH256Script coms pub pad tag87H256D) coms pub tag87H256D
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let w := mkTag87Witness ownerSig wNums tags Sigma B A T
    evalSegwitV0 ops (tagH256Script coms pub pad tag87H256D) w = true ∧
    w.length = 53 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tagH256Script coms pub pad tag87H256D).size = 3111 :=
  tags87H256_complete_of_pickRun tagH256_pick_run ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

/-- Unconditional wire-witness completeness for `tags-87-h256` (`54` wire items = `53` payload
`≤ 80` B + `3,111 B` `witnessScript`). -/
theorem tags87H256_complete_wire
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag87H256D i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep coms pub pad tag87H256D 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tagH256Script coms pub pad tag87H256D) coms pub tag87H256D
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tagH256Script coms pub pad tag87H256D) coms pub tag87H256D
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let sc := tagH256Script coms pub pad tag87H256D
    let wire := mkTag87WireWitness ownerSig wNums tags Sigma B A T sc
    wire.length = 54 ∧
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    wire.dropLast.reverse.length = 53 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 3111 :=
  tags87H256_complete_wire_of_pickRun tagH256_pick_run ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

end PQSB.Script
