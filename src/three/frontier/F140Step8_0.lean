import SplitMore
import F140Start
namespace C24Bank.F140
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_0 : State × Nat := (⟨38,12372033795906338816,1126193374212235,6⟩,12371963358442684416)
theorem scan8_0 : (Fast.scan 11 v8_0.1 v8_0.2).all values.contains = true := by decide +kernel
end C24Bank.F140
