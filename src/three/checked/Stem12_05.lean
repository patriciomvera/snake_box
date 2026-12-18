import ForestExtremalFast
import PairLiteralConfig
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root05 : State × Nat := (⟨26,13834986811089494016,1140867275,5⟩,13546756434786525184)
def list05 : List Nat := []
theorem cover05 :
    (extremalMasks literal6 12 25 6 root05.1 root05.2).all list05.contains = true := by
  decide +kernel
#print axioms cover05
end C3Rank12
