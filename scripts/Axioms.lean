import MetaGraph

/-!
Checks every declaration of this library: none may depend on an axiom
other than `propext`, `Quot.sound` and `Classical.choice`. A `sorry`
shows up as the axiom `sorryAx` and fails the check.

Run with `lake env lean scripts/Axioms.lean`.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut bad : Array (Name × Name) := #[]
  let mut count : Nat := 0
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if (env.header.moduleNames[idx.toNat]!).getRoot == `MetaGraph then
        count := count + 1
        for a in (← collectAxioms n) do
          unless allowed.contains a do bad := bad.push (n, a)
  if bad.isEmpty then
    logInfo m!"{count} declarations checked: only propext, Quot.sound and Classical.choice"
  else
    throwError "axioms outside the allowed three: {bad}"
