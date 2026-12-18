import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17 : State × Nat := (⟨43,1693079904919486464,9223521573120536779,6⟩,1693073307849719808)
theorem early17 : (extremalMasks literal6 12 24 0 v17.1 v17.2).all values.contains = true := by decide +kernel
end C24Bank.F000
