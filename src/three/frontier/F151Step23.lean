import SplitMore
import F151Start
namespace C24Bank.F151
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23 : State × Nat := (⟨51,9853962245051253760,1228075323657072779,6⟩,9241472695728866304)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
end C24Bank.F151
