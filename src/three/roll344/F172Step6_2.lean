import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_2 : State × Nat := (⟨62,10557101013255324672,4901042295030456459,6⟩,180737103049524224)
theorem scan6_2 : (Fast.scan 11 v6_2.1 v6_2.2).all values.contains = true := by decide +kernel
end C24Bank.F172
