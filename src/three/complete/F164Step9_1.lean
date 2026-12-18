import SplitMore
import F164Start
namespace C24Bank.F164
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_1 : State × Nat := (⟨52,15609581243108163584,5910975165538443,6⟩,14447652470526050304)
theorem scan9_1 : (Fast.scan 11 v9_1.1 v9_1.2).all values.contains = true := by decide +kernel
end C24Bank.F164
