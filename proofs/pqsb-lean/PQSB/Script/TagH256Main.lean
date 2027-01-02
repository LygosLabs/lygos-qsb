/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Unconditional top-level theorems for Lygos's `v0.5.0` pure-SHA-256 single-bank 9-gate locks
(**`tags-79-h256-turbo`**, **`tags-85-h256`**, and **`tags-87-h256`**, `PQSB.Script.tagH256Script`,
`N = 91, g = 4, H = 9, m = 5`, zero `OP_SHA1`, zero `OP_RIPEMD160`, zero `OP_HASH160`), wiring
together `PQSB.Script.TagH256Pick` (`tagH256_pick_sound`, `tagH256_pick_run`),
`PQSB.Script.StarCrossKey`, and `PQSB.Script.TagH256Soundness` with zero remaining pick-phase
hypotheses.

## End-to-End Chain Proved Here

* **Bytecode, stack-margin & pure-SHA-256 guarantees (`PQSB.Script.TagH256Bytecode` &
  `PQSB.Script.TagsH256Certificates`):**
  1. `tagH256_fixed_tag_roll_never_touches_pool`: `m = 5` deferred-tag stack margin for BOTH
     `W1a` and `W2-Opt9`.
  2. `tagH256_noRipemd`: zero `OP_SHA1` (`0xa7`), zero `OP_RIPEMD160` (`0xa6`), and zero
     `OP_HASH160` (`0xa9`) opcodes on instruction boundaries.
  3. Exact byte-for-byte agreement with `TagsH256Certificates.body9` (`289 B`), kernel-checked
     SHA-256 digests (`ee650b42...`, `853a2eed...`, `bfbfd78c...`), `3,345 B ≤ 3,600 B`,
     `201 ≤ 201` consensus ops, and Dual-52 BIP-143 alignment (`D_6 = 244 B`, `D_9 = 180 B`).
* **Soundness extraction (`tagH256_accept_extract`):** works for BOTH `W1a` and `W2-Opt9` with
  zero hash-collision or preimage assumptions.
* **Production `tags-79-h256-turbo` (`W1a`, `μ ≤ 1`) secp256k1 density bounds:**
  - Matched-key: `α^1000 * 2^78994 < 1` (`α < 2^(-78.994)`),
  - Unconditional all-18-key: `α^1000 * 2^78854 < 1` (`α < 2^(-78.854)`),
  - RO-averaged all-18-key (zero `hdiff`): `α < 2^(-78.9994)`.
* **Production `tags-85-h256` (`W2-Opt9`, `μ ≤ 4`) secp256k1 density bounds:**
  - Matched-key: `α^1000 * 2^84850 < 1` (`α < 2^(-84.850)`),
  - Unconditional all-18-key: `α^1000 * 2^84843 < 1` (`α < 2^(-84.843)`),
  - RO-averaged all-18-key (zero `hdiff`): `α < 2^(-84.9993)`.
* **Production `tags-87-h256` (`W1a`, `μ ≤ 1`) secp256k1 density bounds:**
  - Matched-key: `α^1000 * 2^86850 < 1` (`α < 2^(-86.850)`),
  - Unconditional all-18-key: `α^1000 * 2^86843 < 1` (`α < 2^(-86.843)`),
  - RO-averaged all-18-key (zero `hdiff`): `α < 2^(-86.9993)`.
* **Wire-witness completeness (`53` wire items = `52` payload `≤ 80` B + `3,345 B`
  `witnessScript`, `201 ≤ 201` ops):** proved for all three locks (`tags-79-h256-turbo`,
  `tags-85-h256`, `tags-87-h256`).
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

/-- Unconditional Layer 1 extraction for `tagH256Script` (both `W1a` and `W2-Opt9`). -/
theorem tagH256_accept_extract
    (sched : PQSB.TagH256Schedule)
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagH256LimitsValid limits)
    (hdz : ∀ i : Fin 9, tagH256GateDeadZoneHits limits i = 0)
    (w : List ByteArray)
    (hacc : evalSegwitV0 ops (tagH256Script sched coms pub pad limits) w = true) :
    ∃ c : TagH256Cert, TagH256Extracted sched ops C dig decodePt coms pub pad limits w c :=
  tagH256_accept_extract_of_pick (tagH256_pick_sound sched) ops C dig decodePt hspec
    coms pub pad limits hc hpub hpad hlim hdz w hacc

open scoped Classical in
/-- Unconditional event inclusion for `TagH256BindingRun` into `StarH256AllKeysEvent`. -/
theorem tagsH256_accept_event_subset_of_binding
    (sched : PQSB.TagH256Schedule) (C : CurveData q E)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagH256LimitsValid limits)
    (hdz : ∀ i : Fin 9, tagH256GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (sPool : Fin 91 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        TagH256BindingRun sched C coms pub pad limits G Tg sPool yHub yGate z) ⊆
      Finset.univ.filter (StarH256AllKeysEvent sched C limits sPool yHub yGate G Tg) :=
  tagH256_accept_event_subset_of_binding (tagH256_pick_sound sched) C coms pub pad limits
    hc hpub hpad hlim hdz G Tg hGcard sPool yHub yGate

open scoped Classical in
/-- Unconditional event inclusion for `TagH256MatchedBindingRun` into the matched-key star event. -/
theorem tagsH256_matched_event_subset_of_binding
    (sched : PQSB.TagH256Schedule) (C : CurveData q E)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagH256LimitsValid limits)
    (hdz : ∀ i : Fin 9, tagH256GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (sPool : Fin 91 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        TagH256MatchedBindingRun sched C coms pub pad limits G Tg sPool yHub yGate z) ⊆
      Finset.univ.filter fun z : Fin 10 → ZMod q =>
        ∃ f : Fin 9 → Fin 91, ∃ g : Fin 4 → Fin 91,
          PQSB.IsTagH256Arrangement sched 91 G Tg f g ∧
          ∀ i : Fin 9, PQSB.RelaxedAccepts C (limits i) (sPool (f i)) yHub (yGate i)
            (z (Fin.last 9)) (z i.castSucc) :=
  tagH256_matched_event_subset_of_binding (tagH256_pick_sound sched) C coms pub pad limits
    hc hpub hpad hlim hdz G Tg hGcard sPool yHub yGate

open scoped Classical in
/-- Unconditional event inclusion for every accepting witness in a fixed context family outside
`Bad` into `StarH256AllKeysEvent`. -/
theorem tagsH256_context_accept_event_subset
    (sched : PQSB.TagH256Schedule) (C : CurveData q E)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagH256LimitsValid limits)
    (hdz : ∀ i : Fin 9, tagH256GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (sPool : Fin 91 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (opsOf : (Fin 10 → ZMod q) → CryptoOps)
    (digOf : (Fin 10 → ZMod q) → SigVersion → ByteArray → Fin 256 → ZMod q)
    (decOf : (Fin 10 → ZMod q) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 10),
      digOf z .witnessV0 (tagH256CodeAfterSep sched coms pub pad limits k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep sched coms pub pad limits (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep sched coms pub pad limits i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod q) → Prop)
    (hbad : ∀ z w c,
      TagH256Extracted sched (opsOf z) C (digOf z) (decOf z) coms pub pad limits w c →
      TagH256OpeningBound C G Tg sPool w c ∨ Bad z) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        (∃ w, evalSegwitV0 (opsOf z) (tagH256Script sched coms pub pad limits) w = true) ∧
          ¬ Bad z) ⊆
      Finset.univ.filter (StarH256AllKeysEvent sched C limits sPool yHub yGate G Tg) :=
  tagH256_context_accept_event_subset (tagH256_pick_sound sched) C coms pub pad limits
    hc hpub hpad hlim hdz G Tg hGcard sPool yHub yGate
    opsOf digOf decOf hspec hz hyHub hyGate Bad hbad

end SoundnessH256

/-! ## Production `tags-79-h256-turbo`, `tags-85-h256`, and `tags-87-h256` Density Bounds -/

section SecpH256Main

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

/-! ### `tags-79-h256-turbo` (`W1a`, `μ ≤ 1`) -/

open scoped Classical in
/-- Unconditional matched-key star-topology density bound for `tags-79-h256-turbo`:
`α^1000 * 2^78994 < 1` (`α < 2^(-78.994)`). -/
theorem tags79H256Turbo_forgery_matched_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w1a 91 G Tg ≤ 1)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256MatchedBindingRun .w1a C coms pub pad tag79TurboD G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78994 < 1 :=
  tags79H256Turbo_forgery_matched_of_pick (tagH256_pick_sound .w1a) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool yHub yGate

open scoped Classical in
/-- **Unconditional top-level script security theorem for `tags-79-h256-turbo`** (`W1a`, `μ ≤ 1`,
ALL 18 pubkeys, ALL 256 sighash bytes): `α^1000 * 2^78854 < 1` (`α < 2^(-78.854)`). -/
theorem tags79H256Turbo_forgery_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w1a 91 G Tg ≤ 1)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 91, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256BindingRun .w1a C coms pub pad tag79TurboD G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78854 < 1 :=
  tags79H256Turbo_forgery_of_pick (tagH256_pick_sound .w1a) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff

open scoped Classical in
theorem tags79H256Turbo_forgery_of_context
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w1a 91 G Tg ≤ 1)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 91, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (opsOf : (Fin 10 → ZMod PQSB.secpQ) → CryptoOps)
    (digOf : (Fin 10 → ZMod PQSB.secpQ) → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decOf : (Fin 10 → ZMod PQSB.secpQ) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 10),
      digOf z .witnessV0 (tagH256CodeAfterSep .w1a coms pub pad tag79TurboD k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep .w1a coms pub pad tag79TurboD (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep .w1a coms pub pad tag79TurboD i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      TagH256Extracted .w1a (opsOf z) C (digOf z) (decOf z) coms pub pad tag79TurboD w c →
      TagH256OpeningBound C G Tg sPool w c ∨ Bad z) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tagH256Script .w1a coms pub pad tag79TurboD) w = true) ∧
          ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78854 < 1 :=
  tags79H256Turbo_forgery_of_context_of_pick (tagH256_pick_sound .w1a) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff
    opsOf digOf decOf hspec hz hyHub hyGate Bad hbad

open scoped Classical in
/-- **RO-averaged top-level script security theorem for `tags-79-h256-turbo`** (ALL 18 pubkeys,
ALL 256 sighash bytes, ZERO `hdiff` hypothesis): `α < 2^(-78.9994)`. -/
theorem tags79H256Turbo_forgery_ro_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w1a 91 G Tg ≤ 1)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 91, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) :
    let α : ℚ := ((Finset.univ.filter (TagH256ROBindingRun .w1a C coms pub pad tag79TurboD
        G Tg sPool yHub)).card : ℚ) /
      ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9)
    α ^ 1000 * 2 ^ 78999 < 1 ∧ α ^ 10000 * 2 ^ 789994 < 1 :=
  tags79H256Turbo_forgery_ro_of_pick (tagH256_pick_sound .w1a) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub

/-! ### `tags-85-h256` (`W2-Opt9`, `μ ≤ 4`) -/

open scoped Classical in
/-- Unconditional matched-key star-topology density bound for `tags-85-h256` (`W2-Opt9`, `μ ≤ 4`):
`α^1000 * 2^84850 < 1` (`α < 2^(-84.850)`). -/
theorem tags85H256_forgery_85_matched_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w2Opt9 91 G Tg ≤ 4)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256MatchedBindingRun .w2Opt9 C coms pub pad tag85H256D G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 84850 < 1 :=
  tags85H256_forgery_85_matched_of_pick (tagH256_pick_sound .w2Opt9) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool yHub yGate

open scoped Classical in
/-- **Unconditional top-level script security theorem for `tags-85-h256`** (`W2-Opt9`, `μ ≤ 4`,
ALL 18 pubkeys, ALL 256 sighash bytes): `α^1000 * 2^84843 < 1` (`α < 2^(-84.843)`). -/
theorem tags85H256_forgery_85_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w2Opt9 91 G Tg ≤ 4)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 91, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256BindingRun .w2Opt9 C coms pub pad tag85H256D G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 84843 < 1 :=
  tags85H256_forgery_85_of_pick (tagH256_pick_sound .w2Opt9) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff

open scoped Classical in
theorem tags85H256_forgery_85_of_context
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w2Opt9 91 G Tg ≤ 4)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 91, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (opsOf : (Fin 10 → ZMod PQSB.secpQ) → CryptoOps)
    (digOf : (Fin 10 → ZMod PQSB.secpQ) → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decOf : (Fin 10 → ZMod PQSB.secpQ) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 10),
      digOf z .witnessV0 (tagH256CodeAfterSep .w2Opt9 coms pub pad tag85H256D k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep .w2Opt9 coms pub pad tag85H256D (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep .w2Opt9 coms pub pad tag85H256D i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      TagH256Extracted .w2Opt9 (opsOf z) C (digOf z) (decOf z) coms pub pad tag85H256D w c →
      TagH256OpeningBound C G Tg sPool w c ∨ Bad z) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tagH256Script .w2Opt9 coms pub pad tag85H256D) w = true) ∧
          ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 84843 < 1 :=
  tags85H256_forgery_85_of_context_of_pick (tagH256_pick_sound .w2Opt9) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff
    opsOf digOf decOf hspec hz hyHub hyGate Bad hbad

open scoped Classical in
/-- **RO-averaged top-level script security theorem for `tags-85-h256`** (`W2-Opt9`, `μ ≤ 4`,
ALL 18 pubkeys, ALL 256 sighash bytes, ZERO `hdiff` hypothesis): `α < 2^(-84.9993)`. -/
theorem tags85H256_forgery_85_ro_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w2Opt9 91 G Tg ≤ 4)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 91, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) :
    let α : ℚ := ((Finset.univ.filter (TagH256ROBindingRun .w2Opt9 C coms pub pad tag85H256D
        G Tg sPool yHub)).card : ℚ) /
      ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9)
    α ^ 1000 * 2 ^ 84999 < 1 ∧ α ^ 10000 * 2 ^ 849993 < 1 :=
  tags85H256_forgery_85_ro_of_pick (tagH256_pick_sound .w2Opt9) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub

/-! ### `tags-87-h256` (`W1a`, `μ ≤ 1`) -/

open scoped Classical in
/-- Unconditional matched-key star-topology density bound for `tags-87-h256`:
`α^1000 * 2^86850 < 1` (`α < 2^(-86.850)`). -/
theorem tags87H256_forgery_87_matched_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w1a 91 G Tg ≤ 1)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256MatchedBindingRun .w1a C coms pub pad tag87H256D G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86850 < 1 :=
  tags87H256_forgery_87_matched_of_pick (tagH256_pick_sound .w1a) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool yHub yGate

open scoped Classical in
/-- **Unconditional top-level script security theorem for `tags-87-h256`** (`W1a`, `μ ≤ 1`,
ALL 18 pubkeys, ALL 256 sighash bytes): `α^1000 * 2^86843 < 1` (`α < 2^(-86.843)`). -/
theorem tags87H256_forgery_87_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w1a 91 G Tg ≤ 1)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 91, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256BindingRun .w1a C coms pub pad tag87H256D G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86843 < 1 :=
  tags87H256_forgery_87_of_pick (tagH256_pick_sound .w1a) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff

open scoped Classical in
theorem tags87H256_forgery_87_of_context
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w1a 91 G Tg ≤ 1)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 91, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (opsOf : (Fin 10 → ZMod PQSB.secpQ) → CryptoOps)
    (digOf : (Fin 10 → ZMod PQSB.secpQ) → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decOf : (Fin 10 → ZMod PQSB.secpQ) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 10),
      digOf z .witnessV0 (tagH256CodeAfterSep .w1a coms pub pad tag87H256D k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep .w1a coms pub pad tag87H256D (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep .w1a coms pub pad tag87H256D i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      TagH256Extracted .w1a (opsOf z) C (digOf z) (decOf z) coms pub pad tag87H256D w c →
      TagH256OpeningBound C G Tg sPool w c ∨ Bad z) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tagH256Script .w1a coms pub pad tag87H256D) w = true) ∧
          ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86843 < 1 :=
  tags87H256_forgery_87_of_context_of_pick (tagH256_pick_sound .w1a) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff
    opsOf digOf decOf hspec hz hyHub hyGate Bad hbad

open scoped Classical in
/-- **RO-averaged top-level script security theorem for `tags-87-h256`** (`W1a`, `μ ≤ 1`,
ALL 18 pubkeys, ALL 256 sighash bytes, ZERO `hdiff` hypothesis): `α < 2^(-86.9993)`. -/
theorem tags87H256_forgery_87_ro_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (hA : PQSB.tagH256ArrangementCount .w1a 91 G Tg ≤ 1)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 91, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) :
    let α : ℚ := ((Finset.univ.filter (TagH256ROBindingRun .w1a C coms pub pad tag87H256D
        G Tg sPool yHub)).card : ℚ) /
      ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9)
    α ^ 1000 * 2 ^ 86999 < 1 ∧ α ^ 10000 * 2 ^ 869993 < 1 :=
  tags87H256_forgery_87_ro_of_pick (tagH256_pick_sound .w1a) C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub

end SecpH256Main

/-! ## Wire-Witness Completeness (`53` wire items, `3,345 B` script, `201` ops) -/

/-- Unconditional generic completeness for `tagH256Script` (both `W1a` and `W2-Opt9`). -/
theorem tagsH256_complete_generic
    (sched : PQSB.TagH256Schedule)
    (ops : CryptoOps) (coms : Fin 91 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hpadTrue : castToBool pad = true)
    (hlim : TagH256LimitsValid limits)
    (hscript : (tagH256Script sched coms pub pad limits).size ≤ MAX_SCRIPT)
    (es : Fin 9 → Fin 91) (ts : Fin 4 → Fin 91) (wNums : Fin 9 → ℕ) (rest : List (Fin 91))
    (hrun : PQSB.tagH256PoolRun sched (List.finRange 91) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 9 → ByteArray)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hpush : ownerSig.size ≤ MAX_PUSH ∧
      (∀ i, (Sigma i).size ≤ MAX_PUSH ∧ (B i).size ≤ MAX_PUSH ∧
        (A i).size ≤ MAX_PUSH ∧ (T i).size ≤ MAX_PUSH) ∧
      (∀ k, (tags k).size ≤ MAX_PUSH))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep sched coms pub pad limits 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      TagH256GateChecks ops (tagH256Script sched coms pub pad limits) sched coms pub limits
        (mkTagH256Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : TagH256HubChecks ops (tagH256Script sched coms pub pad limits) sched coms pub limits
      (mkTagH256Witness ownerSig wNums tags Sigma B A T)) :
    evalSegwitV0 ops (tagH256Script sched coms pub pad limits)
      (mkTagH256Witness ownerSig wNums tags Sigma B A T) = true :=
  tagH256_complete_generic_of_pickRun (tagH256_pick_run sched) ops coms pub pad limits
    hc hpub hpad hpadTrue hlim hscript es ts wNums rest hrun ownerSig tags Sigma B A T
    hS hT hpush hown hgates hhub

/-- Unconditional completeness for `tags-79-h256-turbo` (`3,345 B` script, `52` payload items). -/
theorem tags79H256Turbo_complete
    (ops : CryptoOps) (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 91) (ts : Fin 4 → Fin 91) (wNums : Fin 9 → ℕ) (rest : List (Fin 91))
    (hrun : PQSB.tagH256PoolRun .w1a (List.finRange 91) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag79TurboD i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep .w1a coms pub pad tag79TurboD 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      TagH256GateChecks ops (tagH256Script .w1a coms pub pad tag79TurboD) .w1a coms pub tag79TurboD
        (mkTagH256Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : TagH256HubChecks ops (tagH256Script .w1a coms pub pad tag79TurboD) .w1a coms pub tag79TurboD
      (mkTagH256Witness ownerSig wNums tags Sigma B A T)) :
    let w := mkTagH256Witness ownerSig wNums tags Sigma B A T
    evalSegwitV0 ops (tagH256Script .w1a coms pub pad tag79TurboD) w = true ∧
    w.length = 52 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tagH256Script .w1a coms pub pad tag79TurboD).size = 3345 :=
  tags79H256Turbo_complete_of_pickRun (tagH256_pick_run .w1a) ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

/-- Unconditional wire-witness completeness for `tags-79-h256-turbo` (`53` wire items = `52`
payload `≤ 80` B + `3,345 B` `witnessScript`). -/
theorem tags79H256Turbo_complete_wire
    (ops : CryptoOps) (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 91) (ts : Fin 4 → Fin 91) (wNums : Fin 9 → ℕ) (rest : List (Fin 91))
    (hrun : PQSB.tagH256PoolRun .w1a (List.finRange 91) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag79TurboD i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep .w1a coms pub pad tag79TurboD 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      TagH256GateChecks ops (tagH256Script .w1a coms pub pad tag79TurboD) .w1a coms pub tag79TurboD
        (mkTagH256Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : TagH256HubChecks ops (tagH256Script .w1a coms pub pad tag79TurboD) .w1a coms pub tag79TurboD
      (mkTagH256Witness ownerSig wNums tags Sigma B A T)) :
    let sc := tagH256Script .w1a coms pub pad tag79TurboD
    let wire := mkTagH256WireWitness ownerSig wNums tags Sigma B A T sc
    wire.length = 53 ∧
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    wire.dropLast.reverse.length = 52 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 3345 :=
  tags79H256Turbo_complete_wire_of_pickRun (tagH256_pick_run .w1a) ops coms pub pad hc hpub hpad
    hpadTrue es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

/-- Unconditional completeness for `tags-85-h256` (`W2-Opt9`, `3,345 B` script, `52` payload items). -/
theorem tags85H256_complete
    (ops : CryptoOps) (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 91) (ts : Fin 4 → Fin 91) (wNums : Fin 9 → ℕ) (rest : List (Fin 91))
    (hrun : PQSB.tagH256PoolRun .w2Opt9 (List.finRange 91) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag85H256D i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep .w2Opt9 coms pub pad tag85H256D 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      TagH256GateChecks ops (tagH256Script .w2Opt9 coms pub pad tag85H256D) .w2Opt9 coms pub tag85H256D
        (mkTagH256Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : TagH256HubChecks ops (tagH256Script .w2Opt9 coms pub pad tag85H256D) .w2Opt9 coms pub tag85H256D
      (mkTagH256Witness ownerSig wNums tags Sigma B A T)) :
    let w := mkTagH256Witness ownerSig wNums tags Sigma B A T
    evalSegwitV0 ops (tagH256Script .w2Opt9 coms pub pad tag85H256D) w = true ∧
    w.length = 52 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tagH256Script .w2Opt9 coms pub pad tag85H256D).size = 3345 :=
  tags85H256_complete_of_pickRun (tagH256_pick_run .w2Opt9) ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

/-- Unconditional wire-witness completeness for `tags-85-h256` (`W2-Opt9`, `53` wire items = `52`
payload `≤ 80` B + `3,345 B` `witnessScript`). -/
theorem tags85H256_complete_wire
    (ops : CryptoOps) (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 91) (ts : Fin 4 → Fin 91) (wNums : Fin 9 → ℕ) (rest : List (Fin 91))
    (hrun : PQSB.tagH256PoolRun .w2Opt9 (List.finRange 91) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag85H256D i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep .w2Opt9 coms pub pad tag85H256D 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      TagH256GateChecks ops (tagH256Script .w2Opt9 coms pub pad tag85H256D) .w2Opt9 coms pub tag85H256D
        (mkTagH256Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : TagH256HubChecks ops (tagH256Script .w2Opt9 coms pub pad tag85H256D) .w2Opt9 coms pub tag85H256D
      (mkTagH256Witness ownerSig wNums tags Sigma B A T)) :
    let sc := tagH256Script .w2Opt9 coms pub pad tag85H256D
    let wire := mkTagH256WireWitness ownerSig wNums tags Sigma B A T sc
    wire.length = 53 ∧
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    wire.dropLast.reverse.length = 52 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 3345 :=
  tags85H256_complete_wire_of_pickRun (tagH256_pick_run .w2Opt9) ops coms pub pad hc hpub hpad
    hpadTrue es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

/-- Unconditional completeness for `tags-87-h256` (`W1a`, `3,345 B` script, `52` payload items). -/
theorem tags87H256_complete
    (ops : CryptoOps) (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 91) (ts : Fin 4 → Fin 91) (wNums : Fin 9 → ℕ) (rest : List (Fin 91))
    (hrun : PQSB.tagH256PoolRun .w1a (List.finRange 91) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag87H256D i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep .w1a coms pub pad tag87H256D 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      TagH256GateChecks ops (tagH256Script .w1a coms pub pad tag87H256D) .w1a coms pub tag87H256D
        (mkTagH256Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : TagH256HubChecks ops (tagH256Script .w1a coms pub pad tag87H256D) .w1a coms pub tag87H256D
      (mkTagH256Witness ownerSig wNums tags Sigma B A T)) :
    let w := mkTagH256Witness ownerSig wNums tags Sigma B A T
    evalSegwitV0 ops (tagH256Script .w1a coms pub pad tag87H256D) w = true ∧
    w.length = 52 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tagH256Script .w1a coms pub pad tag87H256D).size = 3345 :=
  tags87H256_complete_of_pickRun (tagH256_pick_run .w1a) ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

/-- Unconditional wire-witness completeness for `tags-87-h256` (`W1a`, `53` wire items = `52`
payload `≤ 80` B + `3,345 B` `witnessScript`). -/
theorem tags87H256_complete_wire
    (ops : CryptoOps) (coms : Fin 91 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 91) (ts : Fin 4 → Fin 91) (wNums : Fin 9 → ℕ) (rest : List (Fin 91))
    (hrun : PQSB.tagH256PoolRun .w1a (List.finRange 91) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag87H256D i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep .w1a coms pub pad tag87H256D 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      TagH256GateChecks ops (tagH256Script .w1a coms pub pad tag87H256D) .w1a coms pub tag87H256D
        (mkTagH256Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : TagH256HubChecks ops (tagH256Script .w1a coms pub pad tag87H256D) .w1a coms pub tag87H256D
      (mkTagH256Witness ownerSig wNums tags Sigma B A T)) :
    let sc := tagH256Script .w1a coms pub pad tag87H256D
    let wire := mkTagH256WireWitness ownerSig wNums tags Sigma B A T sc
    wire.length = 53 ∧
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    wire.dropLast.reverse.length = 52 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 3345 :=
  tags87H256_complete_wire_of_pickRun (tagH256_pick_run .w1a) ops coms pub pad hc hpub hpad
    hpadTrue es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

end PQSB.Script
