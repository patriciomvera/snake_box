import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0 : State × Nat := (⟨52,13974594000766631936,4503600668624075,6⟩,13947290859306221568)
theorem scan0_0 : (Fast.scan 11 v0_0.1 v0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F017
