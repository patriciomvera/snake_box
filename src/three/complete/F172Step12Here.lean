import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v12 : State × Nat := (⟨63,832919039314494464,13835058056900157579,6⟩,220429489992107008)
theorem early12 : (extremalMasks literal6 12 24 0 v12.1 v12.2).all values.contains = true := by decide +kernel
end C24Bank.F172
