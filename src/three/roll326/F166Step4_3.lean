import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_3 : State × Nat := (⟨38,84195326236295168,4629700693660311691,6⟩,84195240336949248)
theorem scan4_3 : (Fast.scan 11 v4_3.1 v4_3.2).all values.contains = true := by decide +kernel
end C24Bank.F166
