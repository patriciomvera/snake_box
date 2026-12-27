import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v15 : State × Nat := (⟨36,12622234195356286976,18014742380597387,6⟩,12622234057917333504)
theorem early15 : (extremalMasks literal6 12 24 0 v15.1 v15.2).all values.contains = true := by decide +kernel
end C24Bank.F081
