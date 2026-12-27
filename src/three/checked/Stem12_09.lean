import ForestExtremalFast
import PairLiteralConfig
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root09 : State × Nat := (⟨26,13834846348479037440,1140899979,5⟩,13546615972176068608)
def list09 : List Nat := []
theorem cover09 :
    (extremalMasks literal6 12 25 6 root09.1 root09.2).all list09.contains = true := by
  decide +kernel
#print axioms cover09
end C3Rank12
