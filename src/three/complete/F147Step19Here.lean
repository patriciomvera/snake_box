import SplitMore
import F147Start
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19 : State × Nat := (⟨46,12622199010984199168,18085042405290123,6⟩,12622194612937688064)
theorem early19 : (extremalMasks literal6 12 24 0 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F147
