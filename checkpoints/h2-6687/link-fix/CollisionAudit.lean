import AfterTwoThree
import Orbit001247
import Link
open Lean
run_cmd do
  let env ← getEnv
  for n in [`FourLink001247,`FourPart014,`FourRoots001247,`Link,`Roots,`Part014] do
    unless env.header.moduleNames.contains n do throwError "missing {n}"
#check noOrdered52_of_four_to_seven
#print axioms noOrdered52_of_four_to_seven
#print axioms Q7.Orbit001247.ordered_excluded
