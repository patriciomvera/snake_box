import SplitMore
import F088Start
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v27_1 : State × Nat := (⟨37,5906189797909594112,576507069432120459,6⟩,5897182529935376384)
theorem scan27_1 : (Fast.scan 11 v27_1.1 v27_1.2).all values.contains = true := by decide +kernel
end C24Bank.F088
