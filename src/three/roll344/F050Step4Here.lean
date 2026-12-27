import SplitMore
import F050Start
namespace C24Bank.F050
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4 : State × Nat := (⟨63,135001559532568576,11529215047913980107,6⟩,98832025025249280)
theorem early4 : (extremalMasks literal6 12 24 0 v4.1 v4.2).all values.contains = true := by decide +kernel
end C24Bank.F050
