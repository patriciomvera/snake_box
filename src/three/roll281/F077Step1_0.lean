import SplitMore
import F077Start
namespace C24Bank.F077
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0 : State × Nat := (⟨62,33538901404811264,14411518808038625419,6⟩,15524502895329280)
theorem scan1_0 : (Fast.scan 11 v1_0.1 v1_0.2).all values.contains = true := by decide +kernel
end C24Bank.F077
