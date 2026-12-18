import SplitMore
import F012Start
namespace C24Bank.F012
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25_0 : State × Nat := (⟨47,14955905725757652992,4679727915749579,6⟩,5732524892809854976)
theorem scan25_0 : (Fast.scan 11 v25_0.1 v25_0.2).all values.contains = true := by decide +kernel
end C24Bank.F012
