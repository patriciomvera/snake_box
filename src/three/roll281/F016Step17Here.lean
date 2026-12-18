import SplitMore
import F016Start
namespace C24Bank.F016
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17 : State × Nat := (⟨45,10272305049806045184,1157460495033192651,6⟩,10272162113294434304)
theorem early17 : (extremalMasks literal6 12 24 0 v17.1 v17.2).all values.contains = true := by decide +kernel
end C24Bank.F016
