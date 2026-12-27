import SplitMore
import F151Start
namespace C24Bank.F151
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22 : State × Nat := (⟨10,9289319043521576960,1513209475132077195,6⟩,9289319043521576960)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F151
