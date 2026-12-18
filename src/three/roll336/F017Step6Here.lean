import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6 : State × Nat := (⟨63,4746683179913445376,11529215046840239307,6⟩,98827626978738176)
theorem early6 : (extremalMasks literal6 12 24 0 v6.1 v6.2).all values.contains = true := by decide +kernel
end C24Bank.F017
