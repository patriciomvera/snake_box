import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_3 : State × Nat := (⟨40,4683337016502386688,72058696452042955,6⟩,4683330419432620032)
theorem scan0_0_3 : (Fast.scan 10 v0_0_3.1 v0_0_3.2).all values.contains = true := by decide +kernel
end C24Bank.F000
