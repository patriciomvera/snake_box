import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v14_2 : State × Nat := (⟨50,183270395019789312,4901042296103936139,6⟩,180737103049524224)
theorem scan14_2 : (Fast.scan 11 v14_2.1 v14_2.2).all values.contains = true := by decide +kernel
end C24Bank.F172
