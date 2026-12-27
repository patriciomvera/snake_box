import SplitMore
import F109Start
namespace C24Bank.F109
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_1 : State × Nat := (⟨44,57717162096197632,3602897295391113355,6⟩,57715993865093120)
theorem scan9_1 : (Fast.scan 11 v9_1.1 v9_1.2).all values.contains = true := by decide +kernel
end C24Bank.F109
