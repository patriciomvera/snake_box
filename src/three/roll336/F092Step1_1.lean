import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_1 : State × Nat := (⟨49,15783211601093459968,9570149282923659,6⟩,15636563138227208192)
theorem scan1_1 : (Fast.scan 11 v1_1.1 v1_1.2).all values.contains = true := by decide +kernel
end C24Bank.F092
