import SplitMore
import F141Start
namespace C24Bank.F141
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6 : State × Nat := (⟨63,3387638429639508992,9277415233729638539,6⟩,505334668122391552)
theorem early6 : (extremalMasks literal6 12 24 0 v6.1 v6.2).all values.contains = true := by decide +kernel
end C24Bank.F141
