import SplitMore
import F167Start
namespace C24Bank.F167
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v31 : State × Nat := (⟨34,5906207510621323264,576473964327510155,6⟩,5905081335836573696)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
end C24Bank.F167
