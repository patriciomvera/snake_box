import SplitMore
import F020Start
namespace C24Bank.F020
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_2 : State × Nat := (⟨47,1185908176293208064,9944088714839868619,6⟩,1185872991921119232)
theorem scan8_2 : (Fast.scan 11 v8_2.1 v8_2.2).all values.contains = true := by decide +kernel
end C24Bank.F020
