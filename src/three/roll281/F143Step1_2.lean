import SplitMore
import F143Start
namespace C24Bank.F143
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_2 : State × Nat := (⟨55,33574085776901120,9835861586630193291,6⟩,6552488012678144)
theorem scan1_2 : (Fast.scan 11 v1_2.1 v1_2.2).all values.contains = true := by decide +kernel
end C24Bank.F143
