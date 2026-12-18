import SplitMore
import F167Start
namespace C24Bank.F167
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨46,5906207510621323264,576544315891818635,6⟩,1294503625129984000)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
end C24Bank.F167
