import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v14_1 : State × Nat := (⟨56,183270395019789312,4971973990235021451,6⟩,38872632438817792)
theorem scan14_1 : (Fast.scan 11 v14_1.1 v14_1.2).all values.contains = true := by decide +kernel
end C24Bank.F172
