import SplitMore
import F074Start
namespace C24Bank.F074
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_1 : State × Nat := (⟨55,105596495440642048,9835861587150295179,6⟩,78574897676419072)
theorem scan3_1 : (Fast.scan 11 v3_1.1 v3_1.2).all values.contains = true := by decide +kernel
end C24Bank.F074
