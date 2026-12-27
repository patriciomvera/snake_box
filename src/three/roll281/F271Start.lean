import Extra452
namespace C24Bank.F271
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨50,8357413669980606464,1125902255947915,6⟩,8336865979500859392)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F271
