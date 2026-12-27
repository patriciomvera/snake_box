import SplitMore
import F075Start
namespace C24Bank.F075
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1 : State × Nat := (⟨48,14919351634881675264,13792274666279051,6⟩,14846168140936904704)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
end C24Bank.F075
