import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22 : State × Nat := (⟨60,11579381845340454912,1514335375781576843,6⟩,9269017644313346048)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F120
