import Early452
import F166Step6HereDef
namespace C24Bank.F166
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at6_12 : ([51, 53, 55, 56] : List Nat).all (Fast.handles v6 12 values) = true := by decide +kernel
end C24Bank.F166
