import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_0 : State × Nat := (⟨57,4683337016502386688,216172785016271051,6⟩,4682771867525709824)
theorem scan0_0_0 : (Fast.scan 10 v0_0_0.1 v0_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F000
