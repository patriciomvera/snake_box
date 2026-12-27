import SplitMore
import F078Start
namespace C24Bank.F078
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_2 : State × Nat := (⟨59,16298579209538764800,579838452376588427,6⟩,6931083188515110912)
theorem scan5_2 : (Fast.scan 11 v5_2.1 v5_2.2).all values.contains = true := by decide +kernel
end C24Bank.F078
