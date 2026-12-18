import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17 : State × Nat := (⟨63,2234734517266940928,9277415232927473803,6⟩,1658273764963517440)
theorem early17 : (extremalMasks literal6 12 24 0 v17.1 v17.2).all values.contains = true := by decide +kernel
end C24Bank.F172
