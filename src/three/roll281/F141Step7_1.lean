import SplitMore
import F141Start
namespace C24Bank.F141
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_1 : State × Nat := (⟨61,10306574626003616768,2337368207951704203,6⟩,939087401072985088)
theorem scan7_1 : (Fast.scan 11 v7_1.1 v7_1.2).all values.contains = true := by decide +kernel
end C24Bank.F141
