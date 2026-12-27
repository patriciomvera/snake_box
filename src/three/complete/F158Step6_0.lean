import SplitMore
import F158Start
namespace C24Bank.F158
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_0 : State × Nat := (⟨38,14673390797777273856,1126192775471243,6⟩,14673320360313619456)
theorem scan6_0 : (Fast.scan 11 v6_0.1 v6_0.2).all values.contains = true := by decide +kernel
end C24Bank.F158
