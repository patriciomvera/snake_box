import Extra452
namespace C24Bank.F157
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,14915745442833892352,72057594860052619,6⟩,14483117304117986304)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F157
