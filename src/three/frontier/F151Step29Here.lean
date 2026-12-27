import SplitMore
import F151Start
namespace C24Bank.F151
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29 : State × Nat := (⟨43,9866894700817155072,1224991193541161099,6⟩,9290433948513731584)
theorem early29 : (extremalMasks literal6 12 24 0 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F151
