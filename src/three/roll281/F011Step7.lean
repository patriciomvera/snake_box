import SplitMore
import F011Start
namespace C24Bank.F011
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7 : State × Nat := (⟨57,5570265632571916288,2458965396815892683,6⟩,4921745087173754880)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
end C24Bank.F011
