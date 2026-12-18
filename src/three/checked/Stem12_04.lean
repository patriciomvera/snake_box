import ForestExtremalFast
import PairLiteralConfig
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root04 : State × Nat := (⟨28,13834986811089494016,1342193867,5⟩,12682065305927950336)
def list04 : List Nat := []
theorem cover04 :
    (extremalMasks literal6 12 25 6 root04.1 root04.2).all list04.contains = true := by
  decide +kernel
#print axioms cover04
end C3Rank12
