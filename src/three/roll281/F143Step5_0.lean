import SplitMore
import F143Start
namespace C24Bank.F143
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_0 : State × Nat := (⟨62,33008936800224256,14555633995980255371,6⟩,14924169546564608)
theorem scan5_0 : (Fast.scan 11 v5_0.1 v5_0.2).all values.contains = true := by decide +kernel
end C24Bank.F143
