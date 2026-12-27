import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v14_0 : State × Nat := (⟨59,183270395019789312,5476377148500517003,6⟩,36894610903008256)
theorem scan14_0 : (Fast.scan 11 v14_0.1 v14_0.2).all values.contains = true := by decide +kernel
end C24Bank.F172
