import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v18_1 : State × Nat := (⟨55,15007323354125312000,189714134537880779,6⟩,5765936918761054208)
theorem scan18_1 : (Fast.scan 11 v18_1.1 v18_1.2).all values.contains = true := by decide +kernel
end C24Bank.F017
