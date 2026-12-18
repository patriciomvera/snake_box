import SplitMore
import F002Start
namespace C24Bank.F002
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_1 : State × Nat := (⟨62,2234224206432960512,4674736413749571787,6⟩,793072325674401792)
theorem scan8_1 : (Fast.scan 11 v8_1.1 v8_1.2).all values.contains = true := by decide +kernel
end C24Bank.F002
