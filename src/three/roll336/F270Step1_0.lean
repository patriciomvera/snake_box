import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0 : State × Nat := (⟨44,7181956574779277312,17594808832139,6⟩,7181849853431906304)
theorem scan1_0 : (Fast.scan 11 v1_0.1 v1_0.2).all values.contains = true := by decide +kernel
end C24Bank.F270
