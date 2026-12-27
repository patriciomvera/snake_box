import SplitMore
import F054Start
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22 : State × Nat := (⟨43,13525068550748774400,1139112367374539,6⟩,12948464861933740032)
theorem early22 : (extremalMasks literal6 12 24 0 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F054
