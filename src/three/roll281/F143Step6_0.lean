import SplitMore
import F143Start
namespace C24Bank.F143
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_0 : State × Nat := (⟨50,4643569055320769536,723953640418619531,6⟩,4625273164654445568)
theorem scan6_0 : (Fast.scan 11 v6_0.1 v6_0.2).all values.contains = true := by decide +kernel
end C24Bank.F143
