import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_2 : State × Nat := (⟨41,15024211975673487360,146087712003474635,6⟩,15024166895696748544)
theorem scan8_2 : (Fast.scan 11 v8_2.1 v8_2.2).all values.contains = true := by decide +kernel
end C24Bank.F023
