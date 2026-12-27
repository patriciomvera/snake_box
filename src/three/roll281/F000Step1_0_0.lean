import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0_0 : State × Nat := (⟨51,6031040287324766208,3377702606500043,6⟩,5994448540352380928)
theorem scan1_0_0 : (Fast.scan 10 v1_0_0.1 v1_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F000
