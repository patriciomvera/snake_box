import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_3 : State × Nat := (⟨28,9289985072653410304,1369094287223964875,6⟩,9289985072652361728)
theorem scan9_3 : (Fast.scan 11 v9_3.1 v9_3.2).all values.contains = true := by decide +kernel
end C24Bank.F017
