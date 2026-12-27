import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v18_3 : State × Nat := (⟨21,15007323354125312000,153685337521013963,6⟩,15007323354124263424)
theorem scan18_3 : (Fast.scan 11 v18_3.1 v18_3.2).all values.contains = true := by decide +kernel
end C24Bank.F017
