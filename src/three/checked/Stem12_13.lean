import ForestExtremalFast
import PairLiteralConfig
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root13 : State × Nat := (⟨28,16140724542637343744,805347467,5⟩,14987803036938929152)
def list13 : List Nat := []
theorem cover13 :
    (extremalMasks literal6 12 25 6 root13.1 root13.2).all list13.contains = true := by
  decide +kernel
#print axioms cover13
end C3Rank12
