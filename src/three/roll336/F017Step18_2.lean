import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v18_2 : State × Nat := (⟨37,15007323354125312000,153685474957870283,6⟩,15007288101033746432)
theorem scan18_2 : (Fast.scan 11 v18_2.1 v18_2.2).all values.contains = true := by decide +kernel
end C24Bank.F017
