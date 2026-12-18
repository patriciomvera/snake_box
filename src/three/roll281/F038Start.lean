import Extra452
namespace C24Bank.F038
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨25,10376222296678596608,1912619211,5⟩,10232107108468523008)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F038
