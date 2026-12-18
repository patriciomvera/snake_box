import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16_1 : State × Nat := (⟨59,1657710815010096128,632755748189806731,6⟩,1225356454555288576)
theorem scan16_1 : (Fast.scan 11 v16_1.1 v16_1.2).all values.contains = true := by decide +kernel
end C24Bank.F172
