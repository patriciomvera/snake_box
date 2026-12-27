import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_2 : State × Nat := (⟨48,5227129354198192128,72339071790514315,6⟩,5226566404244770816)
theorem scan0_0_2 : (Fast.scan 10 v0_0_2.1 v0_0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F247
