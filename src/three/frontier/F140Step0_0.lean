import SplitMore
import F140Start
namespace C24Bank.F140
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0 : State × Nat := (⟨56,9294670366576214016,216172783690887307,6⟩,9294387792087875584)
theorem scan0_0 : (Fast.scan 11 v0_0.1 v0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F140
