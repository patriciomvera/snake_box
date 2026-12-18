import SplitMore
import F089Start
namespace C24Bank.F089
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_0 : State × Nat := (⟨52,5209850391533977600,2319353808750167179,6⟩,5191554449327259648)
theorem scan4_0 : (Fast.scan 11 v4_0.1 v4_0.2).all values.contains = true := by decide +kernel
end C24Bank.F089
