import SplitMore
import F150Start
namespace C24Bank.F150
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v31 : State × Nat := (⟨40,769836466726764544,5764683389605032075,6⟩,769834267703508992)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
end C24Bank.F150
