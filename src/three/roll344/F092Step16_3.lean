import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16_3 : State × Nat := (⟨28,732726867288653824,5782621921883767947,6⟩,732726866751782912)
theorem scan16_3 : (Fast.scan 11 v16_3.1 v16_3.2).all values.contains = true := by decide +kernel
end C24Bank.F092
