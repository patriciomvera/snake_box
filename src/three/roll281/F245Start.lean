import Extra452
namespace C24Bank.F245
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨49,6124189005536039936,144678140747219083,6⟩,6112648531490903040)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F245
