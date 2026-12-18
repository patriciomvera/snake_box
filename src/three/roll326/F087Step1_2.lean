import SplitMore
import F087Start
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_2 : State × Nat := (⟨52,9290692333509017600,1157425105274455179,6⟩,9263389192048607232)
theorem scan1_2 : (Fast.scan 11 v1_2.1 v1_2.2).all values.contains = true := by decide +kernel
end C24Bank.F087
