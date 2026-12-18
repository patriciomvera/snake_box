import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v26 : State × Nat := (⟨40,12876409741946912768,289361774694940811,6⟩,12876389950737612800)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
end C24Bank.F120
