import SplitMore
import F184Start
namespace C24Bank.F184
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v12 : State × Nat := (⟨30,361237072280814592,11583258243211763851,6⟩,361237072213705728)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
end C24Bank.F184
