import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_3 : State × Nat := (⟨42,1333764160638424064,289360676797055115,6⟩,1333683896289595392)
theorem scan5_3 : (Fast.scan 11 v5_3.1 v5_3.2).all values.contains = true := by decide +kernel
end C24Bank.F247
