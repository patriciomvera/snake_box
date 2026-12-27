import ForestExtremalFast
import PairLiteralConfig
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root03 : State × Nat := (⟨31,13834986811089494016,3221242059,5⟩,4611614773563629568)
def list03 : List Nat := []
theorem cover03 :
    (extremalMasks literal6 12 25 6 root03.1 root03.2).all list03.contains = true := by
  decide +kernel
#print axioms cover03
end C3Rank12
