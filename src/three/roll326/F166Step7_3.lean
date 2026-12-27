import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_3 : State × Nat := (⟨38,10460559236441047040,18014674163638411,6⟩,10460488781797523456)
theorem scan7_3 : (Fast.scan 11 v7_3.1 v7_3.2).all values.contains = true := by decide +kernel
end C24Bank.F166
