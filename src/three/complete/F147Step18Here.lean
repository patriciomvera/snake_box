import SplitMore
import F147Start
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v18 : State × Nat := (⟨34,12622199010984199168,18014690840981643,6⟩,12622194612937688064)
theorem early18 : (extremalMasks literal6 12 24 0 v18.1 v18.2).all values.contains = true := by decide +kernel
end C24Bank.F147
