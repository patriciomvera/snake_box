import SplitMore
import F005Start
namespace C24Bank.F005
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_3 : State × Nat := (⟨42,68577863074578432,864695527474745547,6⟩,68576746383081472)
theorem scan2_3 : (Fast.scan 11 v2_3.1 v2_3.2).all values.contains = true := by decide +kernel
end C24Bank.F005
