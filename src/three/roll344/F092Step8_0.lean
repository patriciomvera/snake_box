import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_0 : State × Nat := (⟨49,1945901471925010432,63613344808223883,6⟩,1801504808872443904)
theorem scan8_0 : (Fast.scan 11 v8_0.1 v8_0.2).all values.contains = true := by decide +kernel
end C24Bank.F092
