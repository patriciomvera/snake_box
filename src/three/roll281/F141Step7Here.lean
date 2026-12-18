import SplitMore
import F141Start
namespace C24Bank.F141
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7 : State × Nat := (⟨53,12612980722611782656,31525198738010251,6⟩,10306574626003616768)
theorem early7 : (extremalMasks literal6 12 24 0 v7.1 v7.2).all values.contains = true := by decide +kernel
end C24Bank.F141
