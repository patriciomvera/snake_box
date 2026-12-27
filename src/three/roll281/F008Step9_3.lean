import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_3 : State × Nat := (⟨31,314422065977622528,11673330236610597067,6⟩,314422065977622528)
theorem scan9_3 : (Fast.scan 11 v9_3.1 v9_3.2).all values.contains = true := by decide +kernel
end C24Bank.F008
