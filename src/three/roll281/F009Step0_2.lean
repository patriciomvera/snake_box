import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_2 : State × Nat := (⟨55,179914410505011200,9259400836507783371,6⟩,150641012927102976)
theorem scan0_2 : (Fast.scan 11 v0_2.1 v0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F009
