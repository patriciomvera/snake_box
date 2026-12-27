import SplitMore
import F109Start
namespace C24Bank.F109
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_3 : State × Nat := (⟨37,10470094338716073984,9007338541334667,6⟩,10470059085624508416)
theorem scan1_3 : (Fast.scan 11 v1_3.1 v1_3.2).all values.contains = true := by decide +kernel
end C24Bank.F109
