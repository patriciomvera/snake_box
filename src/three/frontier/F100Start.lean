import Extra452
namespace C24Bank.F100
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨61,10376081834068148224,2305843011092791435,6⟩,999552225510686720)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F100
