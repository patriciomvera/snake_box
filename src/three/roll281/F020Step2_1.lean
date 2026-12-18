import SplitMore
import F020Start
namespace C24Bank.F020
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_1 : State × Nat := (⟨55,15586319579972894720,45035996930131147,6⟩,6342681344794951680)
theorem scan2_1 : (Fast.scan 11 v2_1.1 v2_1.2).all values.contains = true := by decide +kernel
end C24Bank.F020
