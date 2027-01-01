/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Unconditional top-level theorems for Lygos's High-Security Lock (`tags-87`,
`opt-87-1b-n84-d6d0`, `PQSB.Script.tag87Script`), wiring together `PQSB.Script.Tag87Pick`
(`tag87_pick_sound`, `tag87_pick_run`), `PQSB.Script.StarCrossKey`, and
`PQSB.Script.Tag87Soundness` with zero remaining pick-phase hypotheses.

## End-to-End Chain Proved Here

* **Soundness extraction:**
  1. `tags87_accept_extract`: any witness `w` accepted by `evalSegwitV0` on
     `tag87Script coms pub pad limits` (under `CryptoSpec`, with zero hash-collision or
     preimage assumptions) yields `c : Tag87Cert` satisfying `Tag87Extracted` (`w.length = 53`,
     owner ECDSA check at `D_0`, `Tag87Accepts 84`, witness-depth decoding, HASH160/RIPEMD-160
     commitments on the 84-entry pool, `OP_15 CMSV + 3× CSV` Hub verification at `D_9` with
     `CLEANSTACK` forcing `m = 15`, `dummy = ""`, truthy `pad`, and all 9 `OP_SIZE OP_PICK`
     star-gate checks at `D_0..D_8` with DER dead-zone `[64..=73]` excluded).
  2. `tags87_accept_event_subset_of_binding`, `tags87_matched_event_subset_of_binding`, and
     `tags87_context_accept_event_subset`: forward-hashed openings are eliminated by
     `PQSB.isTag87Arrangement_iff_union`, mapping every accepting witness outside `Bad` into
     `Star87AllKeysEvent` (all 18 pubkeys `{A_0..8, B_0..8}`).
* **Production `tags-87` secp256k1 density bounds:**
  1. `tags87_forgery_87_matched_script`: exact matched-key star density bound
     `α^1000 * 2^86994 < 1` (`α < 2^(-86.994)`).
  2. `tags87_forgery_87_script` and `tags87_forgery_87_of_context`: **unconditional** over
     ALL 18 pubkeys `{A_0..8, B_0..8}` at every gate and ALL 256 sighash bytes (`μ ≤ 1`,
     distinct low-S scalars, distinct non-`0x01` hub/gate digests):
     `α^1000 * 2^82183 < 1` (`α < 2^(-82.183)`).
* **Wire-witness completeness (`54` wire items = `53` payload + `2,103 B` `witnessScript`):**
  1. `tags87_complete_generic`, `tags87_complete`, `tags87_complete_wire`: the 54-item
     bottom-first wire witness ends in `tag87Script coms pub pad tag87D87`, satisfies
     `53 ≤ 100` payload items `≤ 80` B and `2,103 ≤ 3,600` B script, and evaluates cleanly
     under `evalSegwitV0` to `[pad]` with `castToBool pad = true`.

## Remaining Open Obligations (`PQSB.Script.Tag87Obligations`)

External trust-boundary obligations (classical adaptive game lifting, bad hash-opening
probability, Bitcoin Core v26.0 consensus refinement, secp256k1/BIP143 `CryptoSpec`, per-funded
script certification, Rust assembler refinement, and whole-tx relay standardness) are isolated
with zero `axiom`s and zero `sorry`s in `PQSB.Script.Tag87Obligations`.
-/
module

public import PQSB.Script.Tag87Pick
public import PQSB.Script.Tag87Soundness
public import PQSB.Script.Tag87Obligations

@[expose] public section

set_option linter.concreteInstances false

namespace PQSB.Script

/-! ## Soundness Extraction & Event Inclusions -/

section Soundness87

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- Unconditional Layer 1 extraction for `tags-87`: any witness accepted by `evalSegwitV0` on
`tag87Script coms pub pad limits` under `CryptoSpec` yields `c : Tag87Cert` satisfying
`Tag87Extracted` (with DER dead-zone `[64..=73]` excluded at every gate). -/
theorem tags87_accept_extract
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (w : List ByteArray)
    (hacc : evalSegwitV0 ops (tag87Script coms pub pad limits) w = true) :
    ∃ c : Tag87Cert, Tag87Extracted ops C dig decodePt coms pub pad limits w c :=
  tag87_accept_extract tag87_pick_sound ops C dig decodePt hspec coms pub pad limits
    hc hpub hpad hlim hdz w hacc

open scoped Classical in
/-- Unconditional event inclusion for `Tag87BindingRun` into `Star87AllKeysEvent`. -/
theorem tags87_accept_event_subset_of_binding
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        Tag87BindingRun C coms pub pad limits G Tg sPool yHub yGate z) ⊆
      Finset.univ.filter (Star87AllKeysEvent C limits sPool yHub yGate G Tg) :=
  tag87_accept_event_subset_of_binding tag87_pick_sound C coms pub pad limits
    hc hpub hpad hlim hdz G Tg hGcard sPool yHub yGate

open scoped Classical in
/-- Unconditional event inclusion for `Tag87MatchedBindingRun` into the matched-key star event. -/
theorem tags87_matched_event_subset_of_binding
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        Tag87MatchedBindingRun C coms pub pad limits G Tg sPool yHub yGate z) ⊆
      Finset.univ.filter fun z : Fin 10 → ZMod q =>
        ∃ f : Fin 9 → Fin 84, ∃ g : Fin 5 → Fin 84,
          PQSB.IsTag87Arrangement 84 G Tg f g ∧
          ∀ i : Fin 9, PQSB.RelaxedAccepts C (limits i) (sPool (f i)) yHub (yGate i)
            (z (Fin.last 9)) (z i.castSucc) :=
  tag87_matched_event_subset_of_binding tag87_pick_sound C coms pub pad limits
    hc hpub hpad hlim hdz G Tg hGcard sPool yHub yGate

open scoped Classical in
/-- Unconditional event inclusion for every accepting witness in a fixed context family outside
`Bad` into `Star87AllKeysEvent`. -/
theorem tags87_context_accept_event_subset
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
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
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad limits k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod q) → Prop)
    (hbad : ∀ z w c,
      Tag87Extracted (opsOf z) C (digOf z) (decOf z) coms pub pad limits w c →
      Tag87OpeningBound C G Tg sPool w c ∨ Bad z) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        (∃ w, evalSegwitV0 (opsOf z) (tag87Script coms pub pad limits) w = true) ∧
          ¬ Bad z) ⊆
      Finset.univ.filter (Star87AllKeysEvent C limits sPool yHub yGate G Tg) :=
  tag87_context_accept_event_subset tag87_pick_sound C coms pub pad limits
    hc hpub hpad hlim hdz G Tg hGcard sPool yHub yGate
    opsOf digOf decOf hspec hz hyHub hyGate Bad hbad

end Soundness87

/-! ## Production `tags-87` Density Bounds -/

section Secp87Main

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- Unconditional matched-key star-topology density bound for `tags-87`:
`α^1000 * 2^86994 < 1` (`α < 2^(-86.994)`). -/
theorem tags87_forgery_87_matched_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        Tag87MatchedBindingRun C coms pub pad tag87D87 G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86994 < 1 :=
  tag87_forgery_87_matched_script tag87_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool yHub yGate

open scoped Classical in
/-- **Unconditional top-level script security theorem for `tags-87`** (covering ALL 18 pubkeys
`{A_0..8, B_0..8}` at every gate and ALL 256 sighash bytes, `μ ≤ 1`, distinct low-S scalars,
distinct non-`0x01` hub/gate digests):
`α^1000 * 2^82183 < 1` (`α < 2^(-82.183)`). -/
theorem tags87_forgery_87_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        Tag87BindingRun C coms pub pad tag87D87 G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 82183 < 1 :=
  tag87_forgery_87_script tag87_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff

open scoped Classical in
/-- Unconditional top-level script security theorem for every accepting witness in a fixed
context family outside `Bad`: `α^1000 * 2^82183 < 1` (`α < 2^(-82.183)`). -/
theorem tags87_forgery_87_of_context
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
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
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad tag87D87 k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad tag87D87 (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad tag87D87 i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      Tag87Extracted (opsOf z) C (digOf z) (decOf z) coms pub pad tag87D87 w c →
      Tag87OpeningBound C G Tg sPool w c ∨ Bad z) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tag87Script coms pub pad tag87D87) w = true) ∧
          ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 82183 < 1 :=
  tag87_forgery_87_of_context tag87_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub yGate hdiff
    opsOf digOf decOf hspec hz hyHub hyGate Bad hbad

open scoped Classical in
/-- **RO-averaged top-level script security theorem for `tags-87`** (ALL 18 pubkeys,
ALL 256 sighash bytes, ZERO `hdiff` hypothesis): `α < 2^(-86.854)` (`α^1000 * 2^86854 < 1`
and `α^10000 * 2^868543 < 1`, **`+4.671` b free** over `2^(-82.183)` on the exact unchanged
shipped script). -/
theorem tags87_forgery_87_ro_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) :
    let α : ℚ := ((Finset.univ.filter (Tag87ROBindingRun C coms pub pad tag87D87
        G Tg sPool yHub)).card : ℚ) /
      ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9)
    α ^ 1000 * 2 ^ 86854 < 1 ∧ α ^ 10000 * 2 ^ 868543 < 1 :=
  tag87_forgery_87_ro_script tag87_pick_sound C hr hc coms pub pad
    hcoms hpub hpad G Tg hGcard hA sPool hs_dist yHub

end Secp87Main

/-! ## Wire-Witness Completeness (`54` wire items, `2,103 B` script) -/

/-- Unconditional generic completeness for `tag87Script`. -/
theorem tags87_complete_generic
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hpadTrue : castToBool pad = true)
    (hlim : Tag87LimitsValid limits)
    (hscript : (tag87Script coms pub pad limits).size ≤ MAX_SCRIPT)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray)
    (hS : ∀ i, ops.hash160 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = coms (ts k))
    (hpush : ownerSig.size ≤ MAX_PUSH ∧
      (∀ i, (Sigma i).size ≤ MAX_PUSH ∧ (B i).size ≤ MAX_PUSH ∧
        (A i).size ≤ MAX_PUSH ∧ (T i).size ≤ MAX_PUSH) ∧
      (∀ k, (tags k).size ≤ MAX_PUSH))
    (hown : checkSig ops .witnessV0 (tag87CodeAfterSep coms pub pad limits 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tag87Script coms pub pad limits) coms pub limits
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tag87Script coms pub pad limits) coms pub limits
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    evalSegwitV0 ops (tag87Script coms pub pad limits)
      (mkTag87Witness ownerSig wNums tags Sigma B A T) = true :=
  tag87_complete_generic tag87_pick_run ops coms pub pad limits hc hpub hpad hpadTrue hlim hscript
    es ts wNums rest hrun ownerSig tags Sigma B A T hS hT hpush hown hgates hhub

/-- Unconditional completeness for `tags-87` (`tag87D87`). -/
theorem tags87_complete
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash160 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag87D87 i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tag87CodeAfterSep coms pub pad tag87D87 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tag87Script coms pub pad tag87D87) coms pub tag87D87
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tag87Script coms pub pad tag87D87) coms pub tag87D87
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let w := mkTag87Witness ownerSig wNums tags Sigma B A T
    evalSegwitV0 ops (tag87Script coms pub pad tag87D87) w = true ∧
    w.length = 53 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tag87Script coms pub pad tag87D87).size = 2103 :=
  tag87_complete tag87_pick_run ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

/-- Unconditional wire-witness completeness for `tags-87`: the 54-item bottom-first wire witness
(`53` payload items `≤ 80` B + `2,103` B `witnessScript`) ends in `tag87Script coms pub pad
tag87D87`, satisfies P2WSH numerical limits, and evaluates cleanly to `[pad]` under
`evalSegwitV0`. -/
theorem tags87_complete_wire
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash160 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag87D87 i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tag87CodeAfterSep coms pub pad tag87D87 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tag87Script coms pub pad tag87D87) coms pub tag87D87
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tag87Script coms pub pad tag87D87) coms pub tag87D87
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let sc := tag87Script coms pub pad tag87D87
    let wire := mkTag87WireWitness ownerSig wNums tags Sigma B A T sc
    wire.length = 54 ∧
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    wire.dropLast.reverse.length = 53 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 2103 :=
  tag87_complete_wire tag87_pick_run ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

end PQSB.Script
