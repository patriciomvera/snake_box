import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_1 : State × Nat := (⟨61,1945901471925010432,2368893404068496523,6⟩,648829594333347840)
theorem scan8_1 : (Fast.scan 11 v8_1.1 v8_1.2).all values.contains = true := by decide +kernel
end C24Bank.F092
