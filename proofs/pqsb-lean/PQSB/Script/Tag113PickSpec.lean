/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Interface specification for workstream (b) (`PQSB.Script.Tag113Pick`): Prop-valued statements of
`tag113_pick_len`, `tag113_pick_sound`, and `tag113_pick_run` for the 113-commitment `tags-80`
pick phase (`AllBlCllllf`, joins `422`). Downstream modules (such as `PQSB.Script.Tag113Soundness`)
can develop against these definitions in parallel with the proofs in `PQSB.Script.Tag113Pick`.
-/
module

public import PQSB.MultiPins113
public import PQSB.Script.Tag113Ops

@[expose] public section

namespace PQSB.Script

/-- Every successful execution of `tag113PickPhase` consumes 22 net stack items, counts 61
operations, advances `pc` by `tag113PickPhase.size`, and leaves `pbegincodehash` unchanged. -/
def Tag113PickLen : Prop :=
  ∀ (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (S : Stack) (n pc pb : ℕ) (st' : ExecState),
    Runs ops ver script tag113PickPhase (mkSt S n pc pb) st' →
    ∃ S', st' = mkSt S' (n + 61) (pc + tag113PickPhase.size) pb ∧
      S'.length + 22 = S.length

/-- **Pick-phase soundness for `tags-80` (including out-of-pool variable `OP_ROLL`).**
From any accepting SegWit v0 execution of `tag113Script coms pub limits` on witness `w` (requiring
only 20-byte commitments and 20-byte RIPEMD-160 outputs, with no collision or preimage assumptions):
* `w` has exactly 44 items;
* there exist 8 opening indices `es`, 3 tag indices `tags`, 8 witness depths `nums`, and a
  surviving pool `rest` accepted by `PQSB.tagPoolRun (List.finRange 113) es tags = some (nums, rest)`;
* each witness number decodes to `nums i` (allowing nonminimal `CScriptNum` encodings);
* each opening `tagWitH w i` hashes via `HASH160` to `coms (es i)` and each tag `tagWitTag w k`
  hashes via `RIPEMD160` to `coms (tags k)`;
* after `segwitDropPool 102`, the stack entering `segwitGatesFrom limits 0` is exactly the
  33-item ECDSA stack `witGroups 0 w 0 8 ++ [tagWitOrdSig w]` at `nOpCount = 112`,
  `pc = (tag113Prefix coms).size`, `pbegincodehash = 0`, and runs through the gates and
  `segwitOrdTail pub` to a single true stack item. -/
def Tag113PickSound : Prop :=
  ∀ (ops : CryptoOps) (coms : Fin 113 → ByteArray) (pub : ByteArray) (limits : Fin 8 → ℕ)
    (w : List ByteArray),
    (∀ b, (ops.ripemd160 b).size = 20) →
    (∀ j, (coms j).size = 20) →
    pub.size ≤ MAX_PUSH →
    (∀ i, limits i ≤ MAX_PUSH) →
    evalSegwitV0 ops (tag113Script coms pub limits) w = true →
    w.length = 44 ∧
    ∃ (es : Fin 8 → Fin 113) (tags : Fin 3 → Fin 113) (nums : Fin 8 → ℕ)
      (rest : List (Fin 113)) (st4 st5 : ExecState) (top : ByteArray),
      PQSB.tagPoolRun (List.finRange 113) es tags = some (nums, rest) ∧
      (∀ i : Fin 8, decodeNum (tagWitNum w i) = some (Int.ofNat (nums i))) ∧
      (∀ i : Fin 8, ops.hash160 (tagWitH w i) = coms (es i)) ∧
      (∀ k : Fin 3, ops.ripemd160 (tagWitTag w k) = coms (tags k)) ∧
      Runs ops .witnessV0 (tag113Script coms pub limits) (segwitGatesFrom limits 0)
        (mkSt (witGroups 0 w 0 8 ++ [tagWitOrdSig w]) 112 (tag113Prefix coms).size 0) st4 ∧
      Runs ops .witnessV0 (tag113Script coms pub limits) (segwitOrdTail pub) st4 st5 ∧
      st5.stack = [top] ∧ castToBool top = true

/-- **Forward pick-phase execution for `tags-80` completeness.** Given a 44-item witness whose
numbers decode to the depths returned by `PQSB.tagPoolRun (List.finRange 113) es ts = some (nums, rest)`
and whose openings and tags hash to `coms (es i)` and `coms (ts k)`, running `tag113PickPhase` on
`(List.finRange 113).map coms ++ w` leaves `rest.map coms ++ (witGroups 0 w 0 8 ++ [tagWitOrdSig w])`
with 61 counted operations. -/
def Tag113PickRun : Prop :=
  ∀ (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (coms : Fin 113 → ByteArray) (w : List ByteArray)
    (es : Fin 8 → Fin 113) (ts : Fin 3 → Fin 113)
    (nums : Fin 8 → ℕ) (rest : List (Fin 113))
    (n pc pb : ℕ),
    w.length = 44 →
    PQSB.tagPoolRun (List.finRange 113) es ts = some (nums, rest) →
    (∀ i : Fin 8, decodeNum (tagWitNum w i) = some (Int.ofNat (nums i))) →
    (∀ i : Fin 8, ops.hash160 (tagWitH w i) = coms (es i)) →
    (∀ k : Fin 3, ops.ripemd160 (tagWitTag w k) = coms (ts k)) →
    n + 61 ≤ MAX_OPS →
    Runs ops ver script tag113PickPhase
      (mkSt ((List.finRange 113).map coms ++ w) n pc pb)
      (mkSt (rest.map coms ++ (witGroups 0 w 0 8 ++ [tagWitOrdSig w]))
        (n + 61) (pc + tag113PickPhase.size) pb)

end PQSB.Script
