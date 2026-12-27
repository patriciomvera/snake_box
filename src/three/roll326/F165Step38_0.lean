import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v38_0 : State × Nat := (⟨38,14481887759000928256,72063384241086603,6⟩,14463873291771969536)
theorem scan38_0 : (Fast.scan 11 v38_0.1 v38_0.2).all values.contains = true := by decide +kernel
end C24Bank.F165
