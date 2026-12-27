import SplitMore
import F167Start
namespace C24Bank.F167
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v33_0 : State × Nat := (⟨44,5834202710321398784,576490439822057611,6⟩,4681210768250897408)
theorem scan33_0 : (Fast.scan 11 v33_0.1 v33_0.2).all values.contains = true := by decide +kernel
end C24Bank.F167
