import SplitMore
import F016Start
namespace C24Bank.F016
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨18,9944703481545752576,1176565402919260363,6⟩,9944703481478643712)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
end C24Bank.F016
