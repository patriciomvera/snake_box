import Extra452
namespace C24Bank.F159
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨52,14983299437307364352,4503600433766539,6⟩,14955996295846953984)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F159
