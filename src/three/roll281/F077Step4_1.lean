import SplitMore
import F077Start
namespace C24Bank.F077
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_1 : State × Nat := (⟨50,67872251493744640,1009932216756654219,6⟩,49576360827420672)
theorem scan4_1 : (Fast.scan 11 v4_1.1 v4_1.2).all values.contains = true := by decide +kernel
end C24Bank.F077
