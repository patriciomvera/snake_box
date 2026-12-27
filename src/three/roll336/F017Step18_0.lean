import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v18_0 : State × Nat := (⟨52,15007323354125312000,158188937146287307,6⟩,13836387382288457728)
theorem scan18_0 : (Fast.scan 11 v18_0.1 v18_0.2).all values.contains = true := by decide +kernel
end C24Bank.F017
