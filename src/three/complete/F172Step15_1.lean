import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v15_1 : State × Nat := (⟨42,832896774204032000,4611760786836070539,6⟩,832886861419511808)
theorem scan15_1 : (Fast.scan 11 v15_1.1 v15_1.2).all values.contains = true := by decide +kernel
end C24Bank.F172
