#!/usr/bin/env bash
set -euo pipefail

# Verify that every declaration in the PQSB and Introspection Lean 4 proof
# libraries depends ONLY on Lean's three standard axioms:
#   propext, Classical.choice, Quot.sound
# (zero sorryAx, zero Lean.ofReduceBool / native_decide, zero custom axioms).

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

audit_library() {
  local dir="$1"
  local root_mod="$2"
  local prefix="$3"
  echo "=== Auditing all declarations in ${prefix} (${dir}) ==="
  (
    cd "${ROOT_DIR}/${dir}"
    lake env lean --stdin <<EOF
import Lean
import ${root_mod}

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : NameSet :=
    NameSet.empty |>.insert \`propext |>.insert \`Classical.choice |>.insert \`Quot.sound
  let mut checked : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  for (name, _) in env.constants.map₁.toList do
    if name.getRoot == \`${prefix} then
      let axioms ← collectAxioms name
      checked := checked + 1
      let extra := axioms.toList.filter (fun a => !allowed.contains a)
      if !extra.isEmpty then
        bad := bad.push (name, extra)
  if checked == 0 then
    throwError "No declarations found under ${prefix}"
  if !bad.isEmpty then
    for (n, ex) in bad do
      IO.eprintln s!"DISALLOWED AXIOM: {n} -> {ex}"
    throwError s!"{bad.size} declaration(s) in ${prefix} use disallowed axioms"
  IO.println s!"PASS: {checked} declarations in ${prefix} use only standard axioms."
EOF
  )
}

audit_library "proofs/pqsb-lean" "PQSB" "PQSB"
audit_library "proofs/introspection-lean" "Introspection" "Introspection"

echo "=== Headline theorem #print axioms ==="
(
  cd "${ROOT_DIR}/proofs/pqsb-lean"
  lake env lean --stdin <<'EOF'
import PQSB.Script.Tag113Main
import PQSB.Script.TagV2Main
import PQSB.Script.Tag87Main
import PQSB.Script.TagH256Main
#print axioms PQSB.Script.tags80_forgery_80_script
#print axioms PQSB.Script.tags80_complete_wire
#print axioms PQSB.Script.tags80v2_forgery_80_script
#print axioms PQSB.Script.tags80v2_forgery_80_ro_script
#print axioms PQSB.Script.tags80v2_complete_wire
#print axioms PQSB.Script.tags87_forgery_87_matched_script
#print axioms PQSB.Script.tags87_forgery_87_script
#print axioms PQSB.Script.tags87_forgery_87_ro_script
#print axioms PQSB.Script.tags87_complete_wire
#print axioms PQSB.Script.tags79H256Turbo_forgery_matched_script
#print axioms PQSB.Script.tags79H256Turbo_forgery_script
#print axioms PQSB.Script.tags79H256Turbo_forgery_ro_script
#print axioms PQSB.Script.tags79H256Turbo_complete_wire
#print axioms PQSB.Script.tags87H256_forgery_87_matched_script
#print axioms PQSB.Script.tags87H256_forgery_87_script
#print axioms PQSB.Script.tags87H256_forgery_87_ro_script
#print axioms PQSB.Script.tags87H256_complete_wire
EOF
)
(
  cd "${ROOT_DIR}/proofs/introspection-lean"
  lake env lean --stdin <<'EOF'
import Introspection.Script.TwoLevel.Tags80
import Introspection.Script.TwoLevel.Pins80
import Introspection.Script.TwoLevel.TagsV2
import Introspection.Script.TwoLevel.Tags87
import Introspection.Script.TwoLevel.TagsH256
#print axioms Introspection.Script.TwoLevel.Tags80.unforgeable_twoLevel_tags80_bitcoin_B28
#print axioms Introspection.Script.TwoLevel.Tags80.unforgeable_twoLevel_tags80_concrete_B28
#print axioms Introspection.Script.TwoLevel.Pins80.unforgeable_twoLevel_pins80_bitcoin_B28
#print axioms Introspection.Script.TwoLevel.Pins80.unforgeable_twoLevel_pins80_concrete_B28
#print axioms Introspection.Script.TwoLevel.TagsV2.unforgeable_twoLevel_tags80v2_bitcoin_B24
#print axioms Introspection.Script.TwoLevel.TagsV2.unforgeable_twoLevel_tags80v2_concrete_B24
#print axioms Introspection.Script.TwoLevel.TagsV2.unforgeable_fresh_tags80v2_concrete
#print axioms Introspection.Script.TwoLevel.TagsV2.unforgeable_twoLevel_tags80v2_ro_B24
#print axioms Introspection.Script.TwoLevel.Tags87.unforgeable_twoLevel_tags87_bitcoin_B28
#print axioms Introspection.Script.TwoLevel.Tags87.unforgeable_twoLevel_tags87_concrete_B28
#print axioms Introspection.Script.TwoLevel.Tags87.unforgeable_fresh_tags87_concrete
#print axioms Introspection.Script.TwoLevel.Tags87.unforgeable_twoLevel_tags87_ro_B28
#print axioms Introspection.Script.TwoLevel.TagsH256.unforgeable_twoLevel_tags79h256turbo_bitcoin_B20
#print axioms Introspection.Script.TwoLevel.TagsH256.unforgeable_twoLevel_tags79h256turbo_concrete_B20
#print axioms Introspection.Script.TwoLevel.TagsH256.unforgeable_twoLevel_tags79h256turbo_bitcoin_B21
#print axioms Introspection.Script.TwoLevel.TagsH256.unforgeable_twoLevel_tags79h256turbo_concrete_B21
#print axioms Introspection.Script.TwoLevel.TagsH256.unforgeable_twoLevel_tags79h256turbo_ro_B21
#print axioms Introspection.Script.TwoLevel.TagsH256.unforgeable_fresh_tags79h256turbo_concrete
#print axioms Introspection.Script.TwoLevel.TagsH256.unforgeable_twoLevel_tags87h256_bitcoin_B28
#print axioms Introspection.Script.TwoLevel.TagsH256.unforgeable_twoLevel_tags87h256_concrete_B28
#print axioms Introspection.Script.TwoLevel.TagsH256.unforgeable_twoLevel_tags87h256_ro_B28
#print axioms Introspection.Script.TwoLevel.TagsH256.unforgeable_fresh_tags87h256_concrete
EOF
)
