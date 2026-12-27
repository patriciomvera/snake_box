import SplitMore
import F002Start
namespace C24Bank.F002
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_1 : State × Nat := (⟨50,10307208082190761984,23643898583740619,6⟩,10016725889045233664)
theorem scan0_1 : (Fast.scan 11 v0_1.1 v0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F002
