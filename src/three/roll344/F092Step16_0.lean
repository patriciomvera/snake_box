import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16_0 : State × Nat := (⟨61,732726867288653824,8088464930829026443,6⟩,579569295049097216)
theorem scan16_0 : (Fast.scan 11 v16_0.1 v16_0.2).all values.contains = true := by decide +kernel
end C24Bank.F092
