import SplitMore
import F012Start
namespace C24Bank.F012
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25_2 : State × Nat := (⟨61,14955905725757652992,2310381999641088203,6⟩,5588418500827021312)
theorem scan25_2 : (Fast.scan 11 v25_2.1 v25_2.2).all values.contains = true := by decide +kernel
end C24Bank.F012
