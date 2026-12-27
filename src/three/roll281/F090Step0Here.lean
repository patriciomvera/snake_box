import SplitMore
import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,14618468284874358784,9007200146080907,6⟩,14577372800835649536)
theorem early0 : (extremalMasks literal6 12 24 0 v0.1 v0.2).all values.contains = true := by decide +kernel
end C24Bank.F090
