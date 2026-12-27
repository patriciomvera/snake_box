import SplitMore
import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_0 : State × Nat := (⟨49,16899822902390554624,5348024910922891,6⟩,16753455914501013504)
theorem scan9_0 : (Fast.scan 11 v9_0.1 v9_0.2).all values.contains = true := by decide +kernel
end C24Bank.F090
