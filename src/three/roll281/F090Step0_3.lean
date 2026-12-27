import SplitMore
import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_3 : State × Nat := (⟨37,14577372800835649536,9007337585034379,6⟩,14577337547744083968)
theorem scan0_3 : (Fast.scan 11 v0_3.1 v0_3.2).all values.contains = true := by decide +kernel
end C24Bank.F090
