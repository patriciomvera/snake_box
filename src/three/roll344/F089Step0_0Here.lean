import SplitMore
import F089Start
namespace C24Bank.F089
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0 : State × Nat := (⟨22,15622771001773785088,661701771,5⟩,15604756603264303104)
theorem early0_0 : (extremalMasks literal6 11 24 0 v0_0.1 v0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F089
