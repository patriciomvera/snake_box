import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v24_0 : State × Nat := (⟨55,6926675246404604928,111745568086196363,6⟩,6917668047149863936)
theorem scan24_0 : (Fast.scan 11 v24_0.1 v24_0.2).all values.contains = true := by decide +kernel
end C24Bank.F278
