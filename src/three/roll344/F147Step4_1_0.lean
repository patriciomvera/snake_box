import SplitMore
import F147Start
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_1_0 : State × Nat := (⟨57,16762484056184062976,217580157271322763,6⟩,13880178095610135552)
theorem scan4_1_0 : (Fast.scan 10 v4_1_0.1 v4_1_0.2).all values.contains = true := by decide +kernel
end C24Bank.F147
