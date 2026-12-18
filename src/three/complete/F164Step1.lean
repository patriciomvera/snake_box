import SplitMore
import F164Start
namespace C24Bank.F164
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1 : State × Nat := (⟨54,11006620966137626624,18014400241770635,6⟩,10964962394706542592)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
end C24Bank.F164
