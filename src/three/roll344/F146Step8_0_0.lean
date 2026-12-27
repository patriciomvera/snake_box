import SplitMore
import F146Start
namespace C24Bank.F146
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_0_0 : State × Nat := (⟨34,14919597633457882112,9007697742573707,6⟩,14918467335504528384)
theorem scan8_0_0 : (Fast.scan 10 v8_0_0.1 v8_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F146
