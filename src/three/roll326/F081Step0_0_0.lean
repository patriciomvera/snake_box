import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_0 : State × Nat := (⟨57,16261143054814019584,144115188584730763,6⟩,13882677302585720832)
theorem scan0_0_0 : (Fast.scan 10 v0_0_0.1 v0_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F081
