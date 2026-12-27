import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20_0 : State × Nat := (⟨47,15059210544792739840,144266920915387595,6⟩,5835838507937964032)
theorem scan20_0 : (Fast.scan 11 v20_0.1 v20_0.2).all values.contains = true := by decide +kernel
end C24Bank.F017
