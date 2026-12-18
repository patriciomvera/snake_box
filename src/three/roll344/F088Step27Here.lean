import SplitMore
import F088Start
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v27 : State × Nat := (⟨45,8212050536748285952,576506931993166987,6⟩,5906189797909594112)
theorem early27 : (extremalMasks literal6 12 24 0 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F088
