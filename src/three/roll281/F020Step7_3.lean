import SplitMore
import F020Start
namespace C24Bank.F020
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_3 : State × Nat := (⟨37,5250925672042332160,2305878331679065291,6⟩,5250925603322855424)
theorem scan7_3 : (Fast.scan 11 v7_3.1 v7_3.2).all values.contains = true := by decide +kernel
end C24Bank.F020
