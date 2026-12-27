import SplitMore
import F111Start
namespace C24Bank.F111
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0 : State × Nat := (⟨52,10974497496981569536,13510800612311179,6⟩,9803280050169053184)
theorem scan1_0 : (Fast.scan 11 v1_0.1 v1_0.2).all values.contains = true := by decide +kernel
end C24Bank.F111
