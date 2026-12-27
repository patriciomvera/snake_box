import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_2 : State × Nat := (⟨47,314422065977622528,11673470971951468747,6⟩,314413269884600320)
theorem scan9_2 : (Fast.scan 11 v9_2.1 v9_2.2).all values.contains = true := by decide +kernel
end C24Bank.F008
