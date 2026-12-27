import SplitMore
import F075Start
namespace C24Bank.F075
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8 : State × Nat := (⟨57,14790999114221092864,153685338091475083,6⟩,14142478568856485888)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
end C24Bank.F075
