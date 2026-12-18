import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_2 : State × Nat := (⟨50,1367839967292686336,289356278944264395,6⟩,1347292276812939264)
theorem scan2_2 : (Fast.scan 11 v2_2.1 v2_2.2).all values.contains = true := by decide +kernel
end C24Bank.F000
