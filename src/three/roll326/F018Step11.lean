import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v11 : State × Nat := (⟨60,98827627249278976,12682136553024144587,6⟩,22248841129500672)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
end C24Bank.F018
