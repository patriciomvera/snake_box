import Extra452
namespace C24Bank.F170
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨49,15347525859092464640,144678138599743627,6⟩,15335985385047327744)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F170
