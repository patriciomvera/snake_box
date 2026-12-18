import Extra452
namespace C24Bank.F339
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨50,1658308949506790400,9278541134437580939,6⟩,1369797081198236672)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F339
