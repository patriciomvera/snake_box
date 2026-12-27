import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_1 : State × Nat := (⟨61,324029598581129216,11529215048668958923,6⟩,314987214954299392)
theorem scan0_1 : (Fast.scan 11 v0_1.1 v0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F008
