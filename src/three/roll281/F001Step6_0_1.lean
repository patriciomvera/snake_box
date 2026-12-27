import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_0_1 : State × Nat := (⟨48,15110297136103686144,1407375655596235,6⟩,15033172992484966400)
theorem scan6_0_1 : (Fast.scan 10 v6_0_1.1 v6_0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F001
