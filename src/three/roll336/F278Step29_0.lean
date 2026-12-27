import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29_0 : State × Nat := (⟨55,2308233502113666048,130885866502520971,6⟩,2305981702299980800)
theorem scan29_0 : (Fast.scan 11 v29_0.1 v29_0.2).all values.contains = true := by decide +kernel
end C24Bank.F278
