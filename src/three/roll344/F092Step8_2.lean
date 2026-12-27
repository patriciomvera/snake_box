import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_2 : State × Nat := (⟨37,1945901471925010432,63050532293756043,6⟩,1945866218833444864)
theorem scan8_2 : (Fast.scan 11 v8_2.1 v8_2.2).all values.contains = true := by decide +kernel
end C24Bank.F092
