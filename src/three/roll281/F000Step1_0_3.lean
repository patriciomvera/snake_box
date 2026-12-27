import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0_3 : State × Nat := (⟨34,6031040287324766208,1125919972683979,6⟩,6031035889278255104)
theorem scan1_0_3 : (Fast.scan 10 v1_0_3.1 v1_0_3.2).all values.contains = true := by decide +kernel
end C24Bank.F000
