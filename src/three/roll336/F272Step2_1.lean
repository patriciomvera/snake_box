import SplitMore
import F272Start
namespace C24Bank.F272
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_1 : State × Nat := (⟨61,5836383985968615424,2305885892516021387,6⟩,4674455282107027456)
theorem scan2_1 : (Fast.scan 11 v2_1.1 v2_1.2).all values.contains = true := by decide +kernel
end C24Bank.F272
