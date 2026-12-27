import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_0 : State × Nat := (⟨50,4643674335702417408,723953640418595019,6⟩,4625378445036093440)
theorem scan7_0 : (Fast.scan 11 v7_0.1 v7_0.2).all values.contains = true := by decide +kernel
end C24Bank.F008
