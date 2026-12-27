import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_3 : State × Nat := (⟨42,1367839967292686336,288234777083932875,6⟩,1367830054508167168)
theorem scan2_3 : (Fast.scan 11 v2_3.1 v2_3.2).all values.contains = true := by decide +kernel
end C24Bank.F000
