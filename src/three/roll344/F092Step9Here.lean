import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9 : State × Nat := (⟨51,4252307568533176320,56294995413746827,6⟩,3675283866276331520)
theorem early9 : (extremalMasks literal6 12 24 0 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F092
