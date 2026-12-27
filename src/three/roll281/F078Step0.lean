import SplitMore
import F078Start
namespace C24Bank.F078
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨57,6987096726064594944,720575940865872011,6⟩,4680688567874224128)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
end C24Bank.F078
