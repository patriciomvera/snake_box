import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v27_2 : State × Nat := (⟨52,13520416311043162112,5629861389713547,6⟩,12358487607181574144)
theorem scan27_2 : (Fast.scan 11 v27_2.1 v27_2.2).all values.contains = true := by decide +kernel
end C24Bank.F120
