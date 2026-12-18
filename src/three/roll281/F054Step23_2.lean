import SplitMore
import F054Start
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23_2 : State × Nat := (⟨56,13452991165501546496,73189009823908043,6⟩,12155954472818843648)
theorem scan23_2 : (Fast.scan 11 v23_2.1 v23_2.2).all values.contains = true := by decide +kernel
end C24Bank.F054
