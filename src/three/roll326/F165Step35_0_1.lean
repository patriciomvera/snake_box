import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v35_0_1 : State × Nat := (⟨51,4680999730737841152,650782241370185867,6⟩,4643282083858613248)
theorem scan35_0_1 : (Fast.scan 10 v35_0_1.1 v35_0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F165
