import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_2 : State × Nat := (⟨49,6002659572928479232,9570152095958219,6⟩,5856011110062227456)
theorem scan3_2 : (Fast.scan 11 v3_2.1 v3_2.2).all values.contains = true := by decide +kernel
end C24Bank.F018
