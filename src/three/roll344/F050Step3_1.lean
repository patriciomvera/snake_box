import SplitMore
import F050Start
namespace C24Bank.F050
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_1 : State × Nat := (⟨52,58422773681225728,3463268115293421771,6⟩,40126831474507776)
theorem scan3_1 : (Fast.scan 11 v3_1.1 v3_1.2).all values.contains = true := by decide +kernel
end C24Bank.F050
