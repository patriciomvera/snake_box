import SplitMore
import F089Start
namespace C24Bank.F089
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_0 : State × Nat := (⟨54,15604756603264303104,18014399171183755,6⟩,10955915613033201664)
theorem scan0_0_0 : (Fast.scan 10 v0_0_0.1 v0_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F089
