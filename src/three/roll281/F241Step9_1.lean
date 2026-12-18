import SplitMore
import F241Start
namespace C24Bank.F241
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_1 : State × Nat := (⟨50,6411773676237099008,1130317935051915,6⟩,6391226002937221120)
theorem scan9_1 : (Fast.scan 11 v9_1.1 v9_1.2).all values.contains = true := by decide +kernel
end C24Bank.F241
