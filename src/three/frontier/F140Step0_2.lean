import SplitMore
import F140Start
namespace C24Bank.F140
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_2 : State × Nat := (⟨49,9294670366576214016,144678139606380683,6⟩,9283129892531077120)
theorem scan0_2 : (Fast.scan 11 v0_2.1 v0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F140
