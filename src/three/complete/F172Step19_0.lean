import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19_0 : State × Nat := (⟨49,11096974141822075904,19984723890708619,6⟩,10952858953746220032)
theorem scan19_0 : (Fast.scan 11 v19_0.1 v19_0.2).all values.contains = true := by decide +kernel
end C24Bank.F172
