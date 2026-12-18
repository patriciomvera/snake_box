import SplitMore
import F054Start
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23_1 : State × Nat := (⟨44,13452991165501546496,1149007972024523,6⟩,12300034407803133952)
theorem scan23_1 : (Fast.scan 11 v23_1.1 v23_1.2).all values.contains = true := by decide +kernel
end C24Bank.F054
