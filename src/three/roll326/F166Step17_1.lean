import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17_1 : State × Nat := (⟨52,9288773685719597056,365073045565513867,6⟩,9261752019234848768)
theorem scan17_1 : (Fast.scan 11 v17_1.1 v17_1.2).all values.contains = true := by decide +kernel
end C24Bank.F166
