import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_0 : State × Nat := (⟨49,16906705623991713792,1970325189578955,6⟩,16753583236661116928)
theorem scan6_0 : (Fast.scan 11 v6_0.1 v6_0.2).all values.contains = true := by decide +kernel
end C24Bank.F009
