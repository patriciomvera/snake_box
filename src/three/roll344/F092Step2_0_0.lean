import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_0_0 : State × Nat := (⟨57,14531773992043282432,144115188987380875,6⟩,13882690496725254144)
theorem scan2_0_0 : (Fast.scan 10 v2_0_0.1 v2_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F092
