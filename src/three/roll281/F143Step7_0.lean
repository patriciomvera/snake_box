import SplitMore
import F143Start
namespace C24Bank.F143
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_0 : State × Nat := (⟨42,4680719354200065024,720589134837624971,6⟩,4680647868764389376)
theorem scan7_0 : (Fast.scan 11 v7_0.1 v7_0.2).all values.contains = true := by decide +kernel
end C24Bank.F143
