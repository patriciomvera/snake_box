import ForestExtremalFast
import PairLiteralConfig
open SnakeForestExtremalFast SnakePairLiteral
namespace Rechecked
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
theorem region81cb6b92a563_empty :
    extremalMasks literal6 12 25 1 ⟨60,4746542717307191296,3458764514592343179,6⟩
      58277913028460544 = [] := by decide +kernel
#print axioms region81cb6b92a563_empty
end Rechecked
