/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Unconditional top-level theorems for Lygos's Standard Lock v2 (`tags-80-v2`,
`opt-v2-57-58-d5d6`, `PQSB.Script.tagV2Script`), wiring together `PQSB.Script.TagV2Pick`
(`tagV2_pick_sound`, `tagV2_pick_run`), `PQSB.Script.StarCrossKey`, and
`PQSB.Script.TagV2Soundness` with zero remaining pick-phase hypotheses.

## End-to-End Chain Proved Here

* **Soundness extraction & dual-bank non-replay:**
  1. `tags80v2_accept_extract`: any witness `w` accepted by `evalSegwitV0` on
     `tagV2Script shared bank0 bank1 pub pad limits` (under `CryptoSpec`, with zero
     hash-collision or preimage assumptions) yields `c : TagV2Cert` satisfying `TagV2Extracted`
     (`w.length = 48`, owner check at `D_0`, selected bank `c.branchIf`, `TagV2Accepts 114`,
     witness-depth decoding, HASH160/RIPEMD-160 commitments on `tagV2BankComs`, `OP_12 CMSV +
     4× CSV` Hub verification at `D_8` with `CLEANSTACK` forcing `m = 12` and `dummy = ""`, and
     all 8 `OP_SIZE OP_PICK` star-gate checks at `D_0..D_7` with DER dead-zone `[64..=73]`
     excluded).
  2. `tags80v2_accept_event_subset_of_binding`, `tags80v2_matched_event_subset_of_binding`, and
     `tags80v2_context_accept_event_subset`: for any `hasPrivate 73` honest disclosure on Bank
     `bHonest`, cross-bank replay is eliminated by `PQSB.dualBank_no_cross_replay_hasPrivate`
     and forward-hashed openings are eliminated by `PQSB.isTagV2Arrangement_iff_union`, mapping
     every accepting witness outside `Bad` into `StarAllKeysEvent` (all 16 pubkeys `{A_0..7, B_0..7}`).
* **Production `tags-80-v2` secp256k1 density bounds:**
  1. `tags80v2_forgery_80_script` and `tags80v2_forgery_80_of_context`: **unconditional** over
     ALL 16 pubkeys `{A_0..7, B_0..7}` at every gate, ALL 256 sighash bytes, and BOTH dual-bank
     branches (`μ ≤ 1`, `hasPrivate 73`, distinct low-S scalars, distinct non-`0x01` hub/gate
     digests): `α^1000 * 2^79725 < 1` (`α < 2^(-79.725)`).
  2. `tags80v2_forgery_80_matched_script`: exact matched-key star density bound
     `α^1000 * 2^79999 < 1` (`α < 2^(-79.999)`).
* **Dual-branch assembly completeness (`OP_IF` / Bank 0 AND `OP_ELSE` / Bank 1):**
  1. `tags80v2_complete_generic`, `tags80v2_complete`, `tags80v2_complete_wire`: for BOTH
     `branchIf = true` (`#[0x01]`) and `branchIf = false` (`#[]`), the 49-item bottom-first wire
     witness ends in `tagV2Script ... tagV2D80`, satisfies `MINIMALIF`, `48 ≤ 100` payload items
     `≤ 80` B, `3,592 ≤ 3,600` B script, and evaluates cleanly under `evalSegwitV0` to `[pad]`
     with `castToBool pad = true`.

## Remaining Open Obligations (`PQSB.Script.TagV2Obligations`)

External trust-boundary obligations (classical adaptive game lifting, bad hash-opening
probability, Bitcoin Core v26.0 consensus refinement, secp256k1/BIP143 `CryptoSpec`, per-funded
script certification, Rust assembler refinement, and whole-tx relay standardness) are isolated
with zero `axiom`s and zero `sorry`s in `PQSB.Script.TagV2Obligations`.
-/
module

public import PQSB.Script.TagV2Pick
public import PQSB.Script.TagV2Soundness
public import PQSB.Script.TagV2Obligations

@[expose] public section

set_option linter.concreteInstances false

namespace PQSB.Script

/-! ## Soundness Extraction & Event Inclusions -/

section SoundnessV2

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- Unconditional Layer 1 extraction for `tags-80-v2`: any witness accepted by `evalSegwitV0` on
`tagV2Script shared bank0 bank1 pub pad limits` under `CryptoSpec` yields `c : TagV2Cert`
satisfying `TagV2Extracted` (with DER dead-zone `[64..=73]` excluded at every gate). -/
theorem tags80v2_accept_extract
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagV2LimitsValid limits)
    (hdz : ∀ (b : Bool) (i : Fin 8), tagV2GateDeadZoneHits limits b i = 0)
    (w : List ByteArray)
    (hacc : evalSegwitV0 ops (tagV2Script shared bank0 bank1 pub pad limits) w = true) :
    ∃ c : TagV2Cert, TagV2Extracted ops C dig decodePt shared bank0 bank1 pub pad limits w c :=
  tagV2_accept_extract tagV2_pick_sound ops C dig decodePt hspec shared bank0 bank1 pub pad
    limits hs hb0 hb1 hpub hpad hlim hdz w hacc

open scoped Classical in
/-- Unconditional event inclusion for `TagV2BindingRun` into `StarAllKeysEvent`. -/
theorem tags80v2_accept_event_subset_of_binding
    (C : CurveData q E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagV2LimitsValid limits)
    (hdz : ∀ (b : Bool) (i : Fin 8), tagV2GateDeadZoneHits limits b i = 0)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 9 → ZMod q =>
        TagV2BindingRun C shared bank0 bank1 pub pad limits bHonest
          (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal yHub yGate z) ⊆
      Finset.univ.filter
        (StarAllKeysEvent C limits (fun j => sGlobal (PQSB.bankEmbed bHonest j)) yHub yGate
          (Finset.univ.image esH) (Finset.univ.image tsH)) :=
  tagV2_accept_event_subset_of_binding tagV2_pick_sound C shared bank0 bank1 pub pad limits
    hs hb0 hb1 hpub hpad hlim hdz bHonest esH tsH haccH hpriv sGlobal yHub yGate

open scoped Classical in
/-- Unconditional event inclusion for `TagV2MatchedBindingRun` into the matched-key star event. -/
theorem tags80v2_matched_event_subset_of_binding
    (C : CurveData q E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagV2LimitsValid limits)
    (hdz : ∀ (b : Bool) (i : Fin 8), tagV2GateDeadZoneHits limits b i = 0)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 9 → ZMod q =>
        TagV2MatchedBindingRun C shared bank0 bank1 pub pad limits bHonest
          (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal yHub yGate z) ⊆
      Finset.univ.filter fun z : Fin 9 → ZMod q =>
        ∃ f : Fin 8 → Fin 114, ∃ g : Fin 4 → Fin 114,
          PQSB.IsTagV2Arrangement 114 (Finset.univ.image esH) (Finset.univ.image tsH) f g ∧
          ∀ i : Fin 8, PQSB.RelaxedAccepts C (limits i)
            (sGlobal (PQSB.bankEmbed bHonest (f i))) yHub (yGate i)
            (z (Fin.last 8)) (z i.castSucc) :=
  tagV2_matched_event_subset_of_binding tagV2_pick_sound C shared bank0 bank1 pub pad limits
    hs hb0 hb1 hpub hpad hlim hdz bHonest esH tsH haccH hpriv sGlobal yHub yGate

open scoped Classical in
/-- Unconditional event inclusion for every accepting witness in a fixed context family outside
`Bad` into `StarAllKeysEvent`. -/
theorem tags80v2_context_accept_event_subset
    (C : CurveData q E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagV2LimitsValid limits)
    (hdz : ∀ (b : Bool) (i : Fin 8), tagV2GateDeadZoneHits limits b i = 0)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (opsOf : (Fin 9 → ZMod q) → CryptoOps)
    (digOf : (Fin 9 → ZMod q) → SigVersion → ByteArray → Fin 256 → ZMod q)
    (decOf : (Fin 9 → ZMod q) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 9),
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8)) v =
        yHub v)
    (hyGate : ∀ z (i : Fin 8) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits i.castSucc) v =
        yGate i v)
    (Bad : (Fin 9 → ZMod q) → Prop)
    (hbad : ∀ z w c,
      TagV2Extracted (opsOf z) C (digOf z) (decOf z) shared bank0 bank1 pub pad limits w c →
      TagV2OpeningBound C bHonest (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal w c ∨
        Bad z) :
    (Finset.univ.filter fun z : Fin 9 → ZMod q =>
        (∃ w, evalSegwitV0 (opsOf z) (tagV2Script shared bank0 bank1 pub pad limits) w = true) ∧
          ¬ Bad z) ⊆
      Finset.univ.filter
        (StarAllKeysEvent C limits (fun j => sGlobal (PQSB.bankEmbed bHonest j)) yHub yGate
          (Finset.univ.image esH) (Finset.univ.image tsH)) :=
  tagV2_context_accept_event_subset tagV2_pick_sound C shared bank0 bank1 pub pad limits
    hs hb0 hb1 hpub hpad hlim hdz bHonest esH tsH haccH hpriv sGlobal yHub yGate
    opsOf digOf decOf hspec hz hyHub hyGate Bad hbad

end SoundnessV2

/-! ## Production `tags-80-v2` Density Bounds -/

section Secp80V2Main

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- Unconditional matched-key star-topology density bound for `tags-80-v2`:
`α^1000 * 2^79999 < 1` (`α < 2^(-79.999)`). -/
theorem tags80v2_forgery_80_matched_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (hA : PQSB.tagV2ArrangementCount 114 (Finset.univ.image esH) (Finset.univ.image tsH) ≤ 1)
    (sGlobal : PQSB.BankEntry 73 41 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 8 → Fin 256 → ZMod PQSB.secpQ) :
    (((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
        TagV2MatchedBindingRun C shared bank0 bank1 pub pad tagV2D80 bHonest
          (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 :=
  tagV2_forgery_80_matched_script tagV2_pick_sound C hr hc shared bank0 bank1 pub pad
    hs hb0 hb1 hpub hpad bHonest esH tsH haccH hpriv hA sGlobal yHub yGate

open scoped Classical in
/-- **Unconditional top-level script security theorem for `tags-80-v2`** (covering ALL 16 pubkeys
`{A_0..7, B_0..7}`, ALL 256 sighash bytes, and BOTH dual-bank branches):
`α^1000 * 2^79725 < 1` (`α < 2^(-79.725)`). -/
theorem tags80v2_forgery_80_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (hA : PQSB.tagV2ArrangementCount 114 (Finset.univ.image esH) (Finset.univ.image tsH) ≤ 1)
    (sGlobal : PQSB.BankEntry 73 41 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 114, a ≠ b →
      sGlobal (PQSB.bankEmbed bHonest a) ≠ sGlobal (PQSB.bankEmbed bHonest b) ∧
      sGlobal (PQSB.bankEmbed bHonest a) ≠ -sGlobal (PQSB.bankEmbed bHonest b))
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 8 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    (((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
        TagV2BindingRun C shared bank0 bank1 pub pad tagV2D80 bHonest
          (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79725 < 1 :=
  tagV2_forgery_80_script tagV2_pick_sound C hr hc shared bank0 bank1 pub pad
    hs hb0 hb1 hpub hpad bHonest esH tsH haccH hpriv hA sGlobal hs_dist yHub yGate hdiff

open scoped Classical in
/-- Unconditional top-level script security theorem for every accepting witness in a fixed
context family outside `Bad`: `α^1000 * 2^79725 < 1` (`α < 2^(-79.725)`). -/
theorem tags80v2_forgery_80_of_context
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (hA : PQSB.tagV2ArrangementCount 114 (Finset.univ.image esH) (Finset.univ.image tsH) ≤ 1)
    (sGlobal : PQSB.BankEntry 73 41 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 114, a ≠ b →
      sGlobal (PQSB.bankEmbed bHonest a) ≠ sGlobal (PQSB.bankEmbed bHonest b) ∧
      sGlobal (PQSB.bankEmbed bHonest a) ≠ -sGlobal (PQSB.bankEmbed bHonest b))
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 8 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (opsOf : (Fin 9 → ZMod PQSB.secpQ) → CryptoOps)
    (digOf : (Fin 9 → ZMod PQSB.secpQ) → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decOf : (Fin 9 → ZMod PQSB.secpQ) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 9),
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 (Fin.last 8)) v =
        yHub v)
    (hyGate : ∀ z (i : Fin 8) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 i.castSucc) v =
        yGate i v)
    (Bad : (Fin 9 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      TagV2Extracted (opsOf z) C (digOf z) (decOf z) shared bank0 bank1 pub pad tagV2D80 w c →
      TagV2OpeningBound C bHonest (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal w c ∨
        Bad z) :
    (((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tagV2Script shared bank0 bank1 pub pad tagV2D80) w = true) ∧
          ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79725 < 1 :=
  tagV2_forgery_80_of_context tagV2_pick_sound C hr hc shared bank0 bank1 pub pad
    hs hb0 hb1 hpub hpad bHonest esH tsH haccH hpriv hA sGlobal hs_dist yHub yGate hdiff
    opsOf digOf decOf hspec hz hyHub hyGate Bad hbad

open scoped Classical in
/-- **RO-averaged top-level script security theorem for `tags-80-v2`** (ALL 16 pubkeys,
ALL 256 sighash bytes, BOTH dual-bank branches, ZERO `hdiff` hypothesis):
`α < 2^(-79.9988)` (`α^1000 * 2^79998 < 1` and `α^10000 * 2^799988 < 1`). -/
theorem tags80v2_forgery_80_ro_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (hA : PQSB.tagV2ArrangementCount 114 (Finset.univ.image esH) (Finset.univ.image tsH) ≤ 1)
    (sGlobal : PQSB.BankEntry 73 41 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 114, a ≠ b →
      sGlobal (PQSB.bankEmbed bHonest a) ≠ sGlobal (PQSB.bankEmbed bHonest b) ∧
      sGlobal (PQSB.bankEmbed bHonest a) ≠ -sGlobal (PQSB.bankEmbed bHonest b))
    (yHub : Fin 256 → ZMod PQSB.secpQ) :
    let α : ℚ := ((Finset.univ.filter (TagV2ROBindingRun C shared bank0 bank1 pub pad tagV2D80
        bHonest (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal yHub)).card : ℚ) /
      ((PQSB.secpQ : ℚ) ^ 9 * ((PQSB.secpQ : ℚ) ^ 256) ^ 8)
    α ^ 1000 * 2 ^ 79998 < 1 ∧ α ^ 10000 * 2 ^ 799988 < 1 :=
  tagV2_forgery_80_ro_script tagV2_pick_sound C hr hc shared bank0 bank1 pub pad
    hs hb0 hb1 hpub hpad bHonest esH tsH haccH hpriv hA sGlobal hs_dist yHub

end Secp80V2Main

/-! ## Dual-Branch Assembly Completeness (`OP_IF` & `OP_ELSE`) -/

/-- Unconditional generic dual-branch completeness for `tagV2Script`. -/
theorem tags80v2_complete_generic
    (ops : CryptoOps) (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hpadTrue : castToBool pad = true)
    (hlim : TagV2LimitsValid limits)
    (hscript : (tagV2Script shared bank0 bank1 pub pad limits).size ≤ MAX_SCRIPT)
    (branchIf : Bool)
    (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114) (wNums : Fin 8 → ℕ) (rest : List (Fin 114))
    (hrun : PQSB.tagV2PoolRun (List.finRange 114) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray)
    (hS : ∀ i, ops.hash160 (Sigma i) = tagV2BankComs shared bank0 bank1 branchIf (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = tagV2BankComs shared bank0 bank1 branchIf (ts k))
    (hpush : ownerSig.size ≤ MAX_PUSH ∧
      (∀ i, (Sigma i).size ≤ MAX_PUSH ∧ (B i).size ≤ MAX_PUSH ∧
        (A i).size ≤ MAX_PUSH ∧ (T i).size ≤ MAX_PUSH) ∧
      (∀ k, (tags k).size ≤ MAX_PUSH))
    (hown : checkSig ops .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 8,
      TagV2GateChecks ops (tagV2Script shared bank0 bank1 pub pad limits) shared bank0 bank1
        pub limits (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)
        i (.b i))
    (hhub : TagV2HubChecks ops (tagV2Script shared bank0 bank1 pub pad limits) shared bank0 bank1
      pub limits (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)) :
    evalSegwitV0 ops (tagV2Script shared bank0 bank1 pub pad limits)
      (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T) = true :=
  tagV2_complete_generic tagV2_pick_run ops shared bank0 bank1 pub pad limits hs hb0 hb1 hpub
    hpad hpadTrue hlim hscript branchIf es ts wNums rest hrun ownerSig tags Sigma B A T hS hT
    hpush hown hgates hhub

/-- Unconditional dual-branch completeness for `tags-80-v2` (`tagV2D80`). -/
theorem tags80v2_complete
    (ops : CryptoOps) (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size = 33)
    (hpad : pad.size = 16) (hpadTrue : castToBool pad = true)
    (branchIf : Bool)
    (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114) (wNums : Fin 8 → ℕ) (rest : List (Fin 114))
    (hrun : PQSB.tagV2PoolRun (List.finRange 114) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) (sS : Fin 8 → ℕ)
    (hS : ∀ i, ops.hash160 (Sigma i) = tagV2BankComs shared bank0 bank1 branchIf (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = tagV2BankComs shared bank0 bank1 branchIf (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tagV2D80 i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 8,
      TagV2GateChecks ops (tagV2Script shared bank0 bank1 pub pad tagV2D80) shared bank0 bank1
        pub tagV2D80 (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)
        i (.b i))
    (hhub : TagV2HubChecks ops (tagV2Script shared bank0 bank1 pub pad tagV2D80) shared bank0 bank1
      pub tagV2D80 (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)) :
    let w := mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T
    evalSegwitV0 ops (tagV2Script shared bank0 bank1 pub pad tagV2D80) w = true ∧
    isMinimalIf (tagV2BranchSel branchIf) = true ∧
    w.length = 48 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tagV2Script shared bank0 bank1 pub pad tagV2D80).size = 3592 :=
  tagV2_complete tagV2_pick_run ops shared bank0 bank1 pub pad hs hb0 hb1 hpub hpad hpadTrue
    branchIf es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

/-- Unconditional dual-branch wire-witness completeness for `tags-80-v2` (BOTH Branch 0 `OP_IF`
and Branch 1 `OP_ELSE`): the 49-item wire witness ends in `tagV2Script ... tagV2D80`, satisfies
`MINIMALIF` and P2WSH numerical limits, and evaluates cleanly to `[pad]` under `evalSegwitV0`. -/
theorem tags80v2_complete_wire
    (ops : CryptoOps) (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size = 33)
    (hpad : pad.size = 16) (hpadTrue : castToBool pad = true)
    (branchIf : Bool)
    (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114) (wNums : Fin 8 → ℕ) (rest : List (Fin 114))
    (hrun : PQSB.tagV2PoolRun (List.finRange 114) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) (sS : Fin 8 → ℕ)
    (hS : ∀ i, ops.hash160 (Sigma i) = tagV2BankComs shared bank0 bank1 branchIf (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = tagV2BankComs shared bank0 bank1 branchIf (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tagV2D80 i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 8,
      TagV2GateChecks ops (tagV2Script shared bank0 bank1 pub pad tagV2D80) shared bank0 bank1
        pub tagV2D80 (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)
        i (.b i))
    (hhub : TagV2HubChecks ops (tagV2Script shared bank0 bank1 pub pad tagV2D80) shared bank0 bank1
      pub tagV2D80 (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)) :
    let sc := tagV2Script shared bank0 bank1 pub pad tagV2D80
    let wire := mkTagV2WireWitness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T sc
    wire.length = 49 ∧
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    isMinimalIf (tagV2BranchSel branchIf) = true ∧
    wire.dropLast.reverse.length = 48 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 3592 :=
  tagV2_complete_wire tagV2_pick_run ops shared bank0 bank1 pub pad hs hb0 hb1 hpub hpad hpadTrue
    branchIf es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub

end PQSB.Script
