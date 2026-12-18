import SplitMore
import F088Start
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v26_0 : State × Nat := (⟨44,8139975350524313600,576490439318750347,6⟩,6987053777197989888)
theorem scan26_0 : (Fast.scan 11 v26_0.1 v26_0.2).all values.contains = true := by decide +kernel
end C24Bank.F088
