import ForestExtremalFast
import PairLiteralConfig
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root06 : State × Nat := (⟨62,13834986811089494016,4611686019501146315,6⟩,3152448494966677504)
def list06 : List Nat := []
theorem cover06 :
    (extremalMasks literal6 12 25 6 root06.1 root06.2).all list06.contains = true := by
  decide +kernel
#print axioms cover06
end C3Rank12
