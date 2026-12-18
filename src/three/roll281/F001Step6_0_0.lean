import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_0_0 : State × Nat := (⟨51,15110297136103686144,3377700492570827,6⟩,15073705389131300864)
theorem scan6_0_0 : (Fast.scan 10 v6_0_0.1 v6_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F001
