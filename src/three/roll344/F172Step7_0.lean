import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_0 : State × Nat := (⟨38,15817305103146157056,1126192509132939,6⟩,15817234665682502656)
theorem scan7_0 : (Fast.scan 11 v7_0.1 v7_0.2).all values.contains = true := by decide +kernel
end C24Bank.F172
