import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v18_0 : State × Nat := (⟨49,10592570983556580352,21955048727683211,6⟩,10448455795480724480)
theorem scan18_0 : (Fast.scan 11 v18_0.1 v18_0.2).all values.contains = true := by decide +kernel
end C24Bank.F172
