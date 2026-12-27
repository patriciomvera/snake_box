import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v34 : State × Nat := (⟨20,14449903189086176256,76842669230301323,6⟩,14449903189081981952)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
end C24Bank.F165
