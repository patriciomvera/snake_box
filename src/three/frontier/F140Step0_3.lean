import SplitMore
import F140Start
namespace C24Bank.F140
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_3 : State × Nat := (⟨41,9294670366576214016,144117388676214923,6⟩,9294660470971564032)
theorem scan0_3 : (Fast.scan 11 v0_3.1 v0_3.2).all values.contains = true := by decide +kernel
end C24Bank.F140
