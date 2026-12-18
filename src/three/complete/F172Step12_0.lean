import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v12_0 : State × Nat := (⟨59,220429489992107008,14411518809203581067,6⟩,74053705875325952)
theorem scan12_0 : (Fast.scan 11 v12_0.1 v12_0.2).all values.contains = true := by decide +kernel
end C24Bank.F172
