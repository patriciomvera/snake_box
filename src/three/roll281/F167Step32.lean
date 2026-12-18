import SplitMore
import F167Start
namespace C24Bank.F167
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v32 : State × Nat := (⟨10,5906207510621323264,576473947147641995,6⟩,5906207510621323264)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
end C24Bank.F167
