import SplitMore
import F050Start
namespace C24Bank.F050
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_1 : State × Nat := (⟨55,10470234801326522368,45035998121312459,6⟩,1226596566148579328)
theorem scan1_1 : (Fast.scan 11 v1_1.1 v1_1.2).all values.contains = true := by decide +kernel
end C24Bank.F050
