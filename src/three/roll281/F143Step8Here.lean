import SplitMore
import F143Start
namespace C24Bank.F143
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8 : State × Nat := (⟨63,4962207525050254336,11673330234463137931,6⟩,314492709603902464)
theorem early8 : (extremalMasks literal6 12 24 0 v8.1 v8.2).all values.contains = true := by decide +kernel
end C24Bank.F143
