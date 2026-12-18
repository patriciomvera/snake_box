import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v14 : State × Nat := (⟨58,3110631868249145344,4917930793362313355,6⟩,2462109123794173952)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
end C24Bank.F081
