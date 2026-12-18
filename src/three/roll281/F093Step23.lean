import SplitMore
import F093Start
namespace C24Bank.F093
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23 : State × Nat := (⟨60,3108111771025539072,5783747821517980811,6⟩,730193575319437312)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
end C24Bank.F093
