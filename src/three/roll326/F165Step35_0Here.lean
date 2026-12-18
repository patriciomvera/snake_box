import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v35_0 : State × Nat := (⟨59,13906623567406302208,648530441556500619,6⟩,4680999730737841152)
theorem early35_0 : (extremalMasks literal6 11 24 0 v35_0.1 v35_0.2).all values.contains = true := by decide +kernel
end C24Bank.F165
