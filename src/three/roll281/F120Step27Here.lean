import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v27 : State × Nat := (⟨36,13524937640295530496,1126261762343051,6⟩,13520416311043162112)
theorem early27 : (extremalMasks literal6 12 24 0 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F120
