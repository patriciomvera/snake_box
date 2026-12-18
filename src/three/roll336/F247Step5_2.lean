import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_2 : State × Nat := (⟨62,1333764160638424064,4901042297177931915,6⟩,180772287287399424)
theorem scan5_2 : (Fast.scan 11 v5_2.1 v5_2.2).all values.contains = true := by decide +kernel
end C24Bank.F247
