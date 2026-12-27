import SplitMore
import F146Start
namespace C24Bank.F146
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_0_1 : State × Nat := (⟨46,14919597633457882112,9078049306882187,6⟩,10307907216983983104)
theorem scan8_0_1 : (Fast.scan 10 v8_0_1.1 v8_0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F146
