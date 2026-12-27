import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_0 : State × Nat := (⟨57,5227129354198192128,216172784889659531,6⟩,4650103452918091776)
theorem scan0_0_0 : (Fast.scan 10 v0_0_0.1 v0_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F247
