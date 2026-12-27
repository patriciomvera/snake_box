import Extra452
namespace C24Bank.F028
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨25,2305771764314275840,3791667403,5⟩,2161656576221642752)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F028
