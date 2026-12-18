import SplitMore
import F147Start
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0 : State × Nat := (⟨25,16405293427261964288,508866699,5⟩,16261178239186108416)
theorem early0_0 : (extremalMasks literal6 11 24 0 v0_0.1 v0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F147
