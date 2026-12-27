import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v36_0 : State × Nat := (⟨59,13906553181482254336,648532640579756171,6⟩,4680929344813793280)
theorem scan36_0 : (Fast.scan 11 v36_0.1 v36_0.2).all values.contains = true := by decide +kernel
end C24Bank.F165
