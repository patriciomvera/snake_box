import SplitMore
import F158Start
namespace C24Bank.F158
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_3 : State × Nat := (⟨42,9415719999722487808,288234775076184203,6⟩,9415639718193790976)
theorem scan2_3 : (Fast.scan 11 v2_3.1 v2_3.2).all values.contains = true := by decide +kernel
end C24Bank.F158
