import Extra452
namespace C24Bank.F095
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,12896967328153993216,360287970256798859,6⟩,11599648060982951936)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F095
