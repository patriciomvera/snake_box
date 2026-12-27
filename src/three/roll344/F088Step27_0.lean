import SplitMore
import F088Start
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v27_0 : State × Nat := (⟨44,5906189797909594112,576524524179211403,6⟩,4753268224583270400)
theorem scan27_0 : (Fast.scan 11 v27_0.1 v27_0.2).all values.contains = true := by decide +kernel
end C24Bank.F088
