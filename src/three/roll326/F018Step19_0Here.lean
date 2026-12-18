import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19_0 : State × Nat := (⟨41,1404860524070445056,9223523771808236747,6⟩,1260744236482961408)
theorem early19_0 : (extremalMasks literal6 11 24 0 v19_0.1 v19_0.2).all values.contains = true := by decide +kernel
end C24Bank.F018
