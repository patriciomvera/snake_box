import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v12_1 : State × Nat := (⟨55,220429489992107008,13871086853919121547,6⟩,218177690178421760)
theorem scan12_1 : (Fast.scan 11 v12_1.1 v12_1.2).all values.contains = true := by decide +kernel
end C24Bank.F172
