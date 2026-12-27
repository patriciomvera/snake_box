import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_0_2 : State × Nat := (⟨54,15110297136103686144,19140299188367563,6⟩,10458078721029963776)
theorem scan6_0_2 : (Fast.scan 10 v6_0_2.1 v6_0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F001
