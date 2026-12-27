import SplitMore
import F088Start
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v27_2 : State × Nat := (⟨61,5906189797909594112,2882349941206860939,6⟩,4744261093511135232)
theorem scan27_2 : (Fast.scan 11 v27_2.1 v27_2.2).all values.contains = true := by decide +kernel
end C24Bank.F088
