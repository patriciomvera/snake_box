import SplitMore
import F164Start
namespace C24Bank.F164
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_2 : State × Nat := (⟨62,10964962394706542592,4629700417595678859,6⟩,588598484500742144)
theorem scan7_2 : (Fast.scan 11 v7_2.1 v7_2.2).all values.contains = true := by decide +kernel
end C24Bank.F164
