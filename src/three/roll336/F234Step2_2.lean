import SplitMore
import F234Start
namespace C24Bank.F234
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_2 : State × Nat := (⟨59,4837006118808978432,579838454982279307,6⟩,4692882134640100352)
theorem scan2_2 : (Fast.scan 11 v2_2.1 v2_2.2).all values.contains = true := by decide +kernel
end C24Bank.F234
