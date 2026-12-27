import Extra452
namespace C24Bank.F281
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨49,6124189005739463680,144678140344565899,6⟩,6112648531694326784)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F281
