import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_1 : State × Nat := (⟨60,4683337016502386688,1224979101547262155,6⟩,67147398447628288)
theorem scan0_0_1 : (Fast.scan 10 v0_0_1.1 v0_0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F000
