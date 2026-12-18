import SplitMore
import F147Start
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_1_1 : State × Nat := (⟨40,16762484056184062976,73466068707094667,6⟩,16762477459114296320)
theorem scan4_1_1 : (Fast.scan 10 v4_1_1.1 v4_1_1.2).all values.contains = true := by decide +kernel
end C24Bank.F147
