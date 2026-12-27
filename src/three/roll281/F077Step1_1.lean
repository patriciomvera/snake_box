import SplitMore
import F077Start
namespace C24Bank.F077
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_1 : State × Nat := (⟨61,33538901404811264,12105675798824931467,6⟩,24496517777981440)
theorem scan1_1 : (Fast.scan 11 v1_1.1 v1_1.2).all values.contains = true := by decide +kernel
end C24Bank.F077
