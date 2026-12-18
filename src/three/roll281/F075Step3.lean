import SplitMore
import F075Start
namespace C24Bank.F075
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3 : State × Nat := (⟨54,5694009341909401600,63050395590643851,6⟩,1081197148693069824)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
end C24Bank.F075
