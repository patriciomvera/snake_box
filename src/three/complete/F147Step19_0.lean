import SplitMore
import F147Start
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19_0 : State × Nat := (⟨42,12622194612937688064,18089440451801227,6⟩,12333954341181325312)
theorem scan19_0 : (Fast.scan 11 v19_0.1 v19_0.2).all values.contains = true := by decide +kernel
end C24Bank.F147
