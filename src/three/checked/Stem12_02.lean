import ForestExtremalFast
import PairLiteralConfig
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root02 : State × Nat := (⟨26,18446668433886289920,67126475,5⟩,18158438057583321088)
def list02 : List Nat := []
theorem cover02 :
    (extremalMasks literal6 12 25 6 root02.1 root02.2).all list02.contains = true := by
  decide +kernel
#print axioms cover02
end C3Rank12
