import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_0 : State × Nat := (⟨62,33538626522710016,14411518808038592715,6⟩,15524228013228032)
theorem scan2_0 : (Fast.scan 11 v2_0.1 v2_0.2).all values.contains = true := by decide +kernel
end C24Bank.F008
