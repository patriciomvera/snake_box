import SplitMore
import F146Start
namespace C24Bank.F146
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_0_2 : State × Nat := (⟨54,14919597633457882112,27022079072186507,6⟩,10306785715123651584)
theorem scan8_0_2 : (Fast.scan 10 v8_0_2.1 v8_0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F146
