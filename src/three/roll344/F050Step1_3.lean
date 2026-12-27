import SplitMore
import F050Start
namespace C24Bank.F050
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_3 : State × Nat := (⟨37,10470234801326522368,9007338541301963,6⟩,10470199548234956800)
theorem scan1_3 : (Fast.scan 11 v1_3.1 v1_3.2).all values.contains = true := by decide +kernel
end C24Bank.F050
