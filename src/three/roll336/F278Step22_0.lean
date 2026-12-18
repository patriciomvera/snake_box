import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22_0 : State × Nat := (⟨55,6935682462839477248,111182618132775051,6⟩,6917668064329995264)
theorem scan22_0 : (Fast.scan 11 v22_0.1 v22_0.2).all values.contains = true := by decide +kernel
end C24Bank.F278
