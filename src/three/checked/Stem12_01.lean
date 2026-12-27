import ForestExtremalFast
import PairLiteralConfig
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root01 : State × Nat := (⟨28,18446655239545421824,268456139,5⟩,17293733734383878144)
def list01 : List Nat := []
theorem cover01 :
    (extremalMasks literal6 12 25 6 root01.1 root01.2).all list01.contains = true := by
  decide +kernel
#print axioms cover01
end C3Rank12
