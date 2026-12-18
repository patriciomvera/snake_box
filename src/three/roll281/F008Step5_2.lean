import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_2 : State × Nat := (⟨42,68012716247482368,1008810714896289995,6⟩,68011599555985408)
theorem scan5_2 : (Fast.scan 11 v5_2.1 v5_2.2).all values.contains = true := by decide +kernel
end C24Bank.F008
