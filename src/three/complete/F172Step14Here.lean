import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v14 : State × Nat := (⟨58,832919039314494464,4899916396197093515,6⟩,183270395019789312)
theorem early14 : (extremalMasks literal6 12 24 0 v14.1 v14.2).all values.contains = true := by decide +kernel
end C24Bank.F172
