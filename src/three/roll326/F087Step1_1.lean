import SplitMore
import F087Start
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_1 : State × Nat := (⟨56,9290692333509017600,1224979099685012619,6⟩,9290409759020679168)
theorem scan1_1 : (Fast.scan 11 v1_1.1 v1_1.2).all values.contains = true := by decide +kernel
end C24Bank.F087
