import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0_2 : State × Nat := (⟨54,6031040287324766208,19140301302296779,6⟩,1378821872251043840)
theorem scan1_0_2 : (Fast.scan 10 v1_0_2.1 v1_0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F000
