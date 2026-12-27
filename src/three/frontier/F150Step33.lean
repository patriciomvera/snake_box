import SplitMore
import F150Start
namespace C24Bank.F150
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v33 : State × Nat := (⟨10,769836466726764544,5764682290093405323,6⟩,769836466659655680)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
end C24Bank.F150
