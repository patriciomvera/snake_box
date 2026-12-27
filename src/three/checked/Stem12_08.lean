import ForestExtremalFast
import PairLiteralConfig
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root08 : State × Nat := (⟨28,13834846348479037440,1342226571,5⟩,12681924843317493760)
def list08 : List Nat := []
theorem cover08 :
    (extremalMasks literal6 12 25 6 root08.1 root08.2).all list08.contains = true := by
  decide +kernel
#print axioms cover08
end C3Rank12
