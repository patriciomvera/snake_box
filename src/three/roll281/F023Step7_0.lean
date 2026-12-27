import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_0 : State × Nat := (⟨55,15564645992573706240,47006321178068171,6⟩,6341273955718930432)
theorem scan7_0 : (Fast.scan 11 v7_0.1 v7_0.2).all values.contains = true := by decide +kernel
end C24Bank.F023
