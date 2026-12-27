import SplitMore
import F052Start
namespace C24Bank.F052
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_0 : State × Nat := (⟨42,1221936973312172032,720589135710011595,6⟩,1221935856620675072)
theorem scan9_0 : (Fast.scan 11 v9_0.1 v9_0.2).all values.contains = true := by decide +kernel
end C24Bank.F052
