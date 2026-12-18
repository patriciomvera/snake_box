import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16_2 : State × Nat := (⟨44,732726867288653824,5782639513801376907,6⟩,732690514685460480)
theorem scan16_2 : (Fast.scan 11 v16_2.1 v16_2.2).all values.contains = true := by decide +kernel
end C24Bank.F092
