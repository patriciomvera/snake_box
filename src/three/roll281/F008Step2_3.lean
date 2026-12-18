import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_3 : State × Nat := (⟨47,33538626522710016,9799973527099560139,6⟩,33503442150621184)
theorem scan2_3 : (Fast.scan 11 v2_3.1 v2_3.2).all values.contains = true := by decide +kernel
end C24Bank.F008
