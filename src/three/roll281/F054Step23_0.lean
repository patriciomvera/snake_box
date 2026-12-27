import SplitMore
import F054Start
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23_0 : State × Nat := (⟨41,13452991165501546496,1133614809235659,6⟩,13308840793053601792)
theorem scan23_0 : (Fast.scan 11 v23_0.1 v23_0.2).all values.contains = true := by decide +kernel
end C24Bank.F054
