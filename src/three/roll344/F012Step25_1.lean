import SplitMore
import F012Start
namespace C24Bank.F012
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25_1 : State × Nat := (⟨41,14955905725757652992,4541189450649803,6⟩,14811780642077147136)
theorem scan25_1 : (Fast.scan 11 v25_1.1 v25_1.2).all values.contains = true := by decide +kernel
end C24Bank.F012
