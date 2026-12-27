import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v28_1 : State × Nat := (⟨59,12948464862083678208,577599864607916171,6⟩,3580977637018828800)
theorem scan28_1 : (Fast.scan 11 v28_1.1 v28_1.2).all values.contains = true := by decide +kernel
end C24Bank.F120
