import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_3 : State × Nat := (⟨47,324029598581129216,9223512776943620299,6⟩,323985618116018176)
theorem scan0_3 : (Fast.scan 11 v0_3.1 v0_3.2).all values.contains = true := by decide +kernel
end C24Bank.F008
