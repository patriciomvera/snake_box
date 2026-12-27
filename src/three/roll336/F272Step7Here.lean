import SplitMore
import F272Start
namespace C24Bank.F272
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7 : State × Nat := (⟨12,7133420747370790912,23092093031563,6⟩,7133420747102355456)
theorem early7 : (extremalMasks literal6 12 24 0 v7.1 v7.2).all values.contains = true := by decide +kernel
end C24Bank.F272
