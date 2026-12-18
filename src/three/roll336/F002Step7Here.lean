import SplitMore
import F002Start
namespace C24Bank.F002
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7 : State × Nat := (⟨36,14919456913132617728,13510868140585163,6⟩,14919456913132617728)
theorem early7 : (extremalMasks literal6 12 24 0 v7.1 v7.2).all values.contains = true := by decide +kernel
end C24Bank.F002
