import SplitMore
import F146Start
namespace C24Bank.F146
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_1 : State × Nat := (⟨59,14213447646412276736,588282701596897419,6⟩,4701836437178549248)
theorem scan4_1 : (Fast.scan 11 v4_1.1 v4_1.2).all values.contains = true := by decide +kernel
end C24Bank.F146
