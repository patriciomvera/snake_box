import SplitMore
import F164Start
namespace C24Bank.F164
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8 : State × Nat := (⟨51,15614647792688955392,3377700375142539,6⟩,15001595293413146624)
theorem early8 : (extremalMasks literal6 12 24 0 v8.1 v8.2).all values.contains = true := by decide +kernel
end C24Bank.F164
