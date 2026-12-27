import SplitMore
import F140Start
namespace C24Bank.F140
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_1 : State × Nat := (⟨42,12372033795906338816,1130316542816395,6⟩,12371953531557511168)
theorem scan8_1 : (Fast.scan 11 v8_1.1 v8_1.2).all values.contains = true := by decide +kernel
end C24Bank.F140
