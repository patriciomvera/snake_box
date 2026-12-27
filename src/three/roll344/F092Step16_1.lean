import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16_1 : State × Nat := (⟨56,732726867288653824,5854679515653260427,6⟩,588329104724459520)
theorem scan16_1 : (Fast.scan 11 v16_1.1 v16_1.2).all values.contains = true := by decide +kernel
end C24Bank.F092
