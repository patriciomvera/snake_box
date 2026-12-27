import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16_0 : State × Nat := (⟨49,1657710815010096128,56857945839804555,6⟩,1513314151957529600)
theorem scan16_0 : (Fast.scan 11 v16_0.1 v16_0.2).all values.contains = true := by decide +kernel
end C24Bank.F172
