import SplitMore
import F012Start
namespace C24Bank.F012
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨34,16897698356250279936,5910991960297675,6⟩,16897693958203768832)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
end C24Bank.F012
