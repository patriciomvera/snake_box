import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19_0_0 : State × Nat := (⟨40,1260744236482961408,9223524871319864523,6⟩,1188669050258989056)
theorem scan19_0_0 : (Fast.scan 10 v19_0_0.1 v19_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F018
