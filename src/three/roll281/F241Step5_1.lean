import SplitMore
import F241Start
namespace C24Bank.F241
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_1 : State × Nat := (⟨42,6391306267281854464,1130317935313035,6⟩,6391226002933026816)
theorem scan5_1 : (Fast.scan 11 v5_1.1 v5_1.2).all values.contains = true := by decide +kernel
end C24Bank.F241
