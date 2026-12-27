import Orbit001247
open Lean
run_cmd do
  let env ← getEnv
  for n in [`Link, `Part014, `Roots] do
    if env.header.moduleNames.contains n then throwError "stale {n}"
  for n in [`FourLink001247, `FourPart014, `FourRoots001247] do
    unless env.header.moduleNames.contains n do throwError "missing {n}"
#print axioms Q7.Orbit001247.ordered_excluded
