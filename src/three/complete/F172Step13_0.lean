import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v13_0 : State × Nat := (⟨56,760843853090522112,5836665118690156683,6⟩,616446090509550592)
theorem scan13_0 : (Fast.scan 11 v13_0.1 v13_0.2).all values.contains = true := by decide +kernel
end C24Bank.F172
