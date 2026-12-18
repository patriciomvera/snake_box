import SplitMore
import F050Start
namespace C24Bank.F050
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_2 : State × Nat := (⟨49,10470234801326522368,9570151055769803,6⟩,10467701526536126464)
theorem scan1_2 : (Fast.scan 11 v1_2.1 v1_2.2).all values.contains = true := by decide +kernel
end C24Bank.F050
