import SplitMore
import F088Start
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v21 : State × Nat := (⟨34,8156075482109968384,579838469405197451,6⟩,8156075207232061440)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
end C24Bank.F088
