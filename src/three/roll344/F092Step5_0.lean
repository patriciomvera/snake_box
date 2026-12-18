import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_0 : State × Nat := (⟨49,16899822902960979968,5348024630166667,6⟩,16753455915071438848)
theorem scan5_0 : (Fast.scan 11 v5_0.1 v5_0.2).all values.contains = true := by decide +kernel
end C24Bank.F092
