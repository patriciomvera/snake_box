import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_2 : State × Nat := (⟨48,4683337016502386688,72339071917125835,6⟩,4677144567014752256)
theorem scan0_0_2 : (Fast.scan 10 v0_0_2.1 v0_0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F000
