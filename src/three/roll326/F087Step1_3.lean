import SplitMore
import F087Start
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_3 : State × Nat := (⟨44,9290692333509017600,1152939097833129099,6⟩,9290655980905824256)
theorem scan1_3 : (Fast.scan 11 v1_3.1 v1_3.2).all values.contains = true := by decide +kernel
end C24Bank.F087
