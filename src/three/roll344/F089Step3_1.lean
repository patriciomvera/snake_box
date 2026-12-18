import SplitMore
import F089Start
namespace C24Bank.F089
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_1 : State × Nat := (⟨59,26770307822911488,12105675799026254987,6⟩,24509711916204032)
theorem scan3_1 : (Fast.scan 11 v3_1.1 v3_1.2).all values.contains = true := by decide +kernel
end C24Bank.F089
