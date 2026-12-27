import SplitMore
import F002Start
namespace C24Bank.F002
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_2 : State × Nat := (⟨62,10307208082190761984,4634204017104285899,6⟩,795605669184274432)
theorem scan0_2 : (Fast.scan 11 v0_2.1 v0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F002
