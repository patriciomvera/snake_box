import SplitMore
import F111Start
namespace C24Bank.F111
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_3 : State × Nat := (⟨37,10974497496981569536,9007338423894155,6⟩,10974462243890003968)
theorem scan1_3 : (Fast.scan 11 v1_3.1 v1_3.2).all values.contains = true := by decide +kernel
end C24Bank.F111
