import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_0 : State × Nat := (⟨61,192369953100267520,3458764516443324555,6⟩,39212381397581824)
theorem scan2_0 : (Fast.scan 11 v2_0.1 v2_0.2).all values.contains = true := by decide +kernel
end C24Bank.F270
