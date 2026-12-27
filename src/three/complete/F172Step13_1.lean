import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v13_1 : State × Nat := (⟨44,760843853090522112,5764625116838273163,6⟩,760842684859417600)
theorem scan13_1 : (Fast.scan 11 v13_1.1 v13_1.2).all values.contains = true := by decide +kernel
end C24Bank.F172
