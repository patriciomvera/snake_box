import SplitMore
import F143Start
namespace C24Bank.F143
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_2 : State × Nat := (⟨37,4921674990962869248,2458965534302056587,6⟩,4921674922243392512)
theorem scan9_2 : (Fast.scan 11 v9_2.1 v9_2.2).all values.contains = true := by decide +kernel
end C24Bank.F143
