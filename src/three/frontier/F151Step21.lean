import SplitMore
import F151Start
namespace C24Bank.F151
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v21 : State × Nat := (⟨18,9289319043521576960,1513209475132338315,6⟩,9289319043517382656)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
end C24Bank.F151
