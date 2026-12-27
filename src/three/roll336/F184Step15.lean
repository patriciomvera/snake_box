import SplitMore
import F184Start
namespace C24Bank.F184
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v15 : State × Nat := (⟨34,76666129603363840,11568621560524742795,6⟩,76661456678945792)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
end C24Bank.F184
