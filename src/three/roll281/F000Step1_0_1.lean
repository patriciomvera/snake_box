import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0_1 : State × Nat := (⟨48,6031040287324766208,1407377769525451,6⟩,5953916143706046464)
theorem scan1_0_1 : (Fast.scan 10 v1_0_1.1 v1_0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F000
