import SplitMore
import F011Start
namespace C24Bank.F011
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,5694149806696693760,63050395054788811,6⟩,1081337888362463232)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
end C24Bank.F011
