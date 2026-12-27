import Extra452
namespace C24Bank.F029
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨21,2305771764314275840,3760210123,5⟩,2296764565058486272)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F029
