import SplitMore
import F241Start
namespace C24Bank.F241
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_0 : State × Nat := (⟨44,1801195965530509312,92361778562187,6⟩,648239207832092672)
theorem scan8_0 : (Fast.scan 11 v8_0.1 v8_0.2).all values.contains = true := by decide +kernel
end C24Bank.F241
