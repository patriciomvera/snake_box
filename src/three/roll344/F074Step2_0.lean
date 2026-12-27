import SplitMore
import F074Start
namespace C24Bank.F074
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_0 : State × Nat := (⟨56,68437400468324352,936748723466195083,6⟩,68154825979985920)
theorem scan2_0 : (Fast.scan 11 v2_0.1 v2_0.2).all values.contains = true := by decide +kernel
end C24Bank.F074
