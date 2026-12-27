import SplitMore
import F088Start
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22 : State × Nat := (⟨48,8165082698544578560,579556977248617611,6⟩,8088521504879280128)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F088
