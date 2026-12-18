import SplitMore
import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v34 : State × Nat := (⟨43,16788856942060896256,72071887974346891,6⟩,16212396189757472768)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
end C24Bank.F145
