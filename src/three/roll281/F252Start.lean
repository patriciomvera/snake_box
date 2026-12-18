import Extra452
import Far0169
namespace C24Bank.F252
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨37,6867285005652202496,9007339380179083,6⟩,6867249752560636928)
def values : List Nat := [678139621865197707, 6425593715513136267, 6425627748850504843, 6425627748854695051]
theorem ready678139621865197707 : Closed 678139621865197707 := by
  intro r x y z mark
  exact C24Far.donor169 mark
theorem ready6425593715513136267 : Closed 6425593715513136267 := by
  intro r x y z mark
  exact C24Far.donor544 mark
theorem ready6425627748850504843 : Closed 6425627748850504843 := by
  intro r x y z mark
  exact C24Far.donor545 mark
theorem ready6425627748854695051 : Closed 6425627748854695051 := by
  intro r x y z mark
  exact C24Far.donor546 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready678139621865197707 h) ?_
  refine add (fun h => ready6425593715513136267 h) ?_
  refine add (fun h => ready6425627748850504843 h) ?_
  refine add (fun h => ready6425627748854695051 h) ?_
  exact empty
end C24Bank.F252
