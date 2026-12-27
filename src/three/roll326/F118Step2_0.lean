import SplitMore
import F118Start
namespace C24Bank.F118
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_0 : State × Nat := (⟨56,10704279457755037696,216172783765340299,6⟩,9262845002508140544)
theorem scan2_0 : (Fast.scan 11 v2_0.1 v2_0.2).all values.contains = true := by decide +kernel
end C24Bank.F118
