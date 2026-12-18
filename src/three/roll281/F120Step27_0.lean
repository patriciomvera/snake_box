import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v27_0 : State × Nat := (⟨37,13520416311043162112,1126399201296523,6⟩,13511373927416332288)
theorem scan27_0 : (Fast.scan 11 v27_0.1 v27_0.2).all values.contains = true := by decide +kernel
end C24Bank.F120
