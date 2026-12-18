import Early452
import F001Step6HereDef
namespace C24Bank.F001
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at6_8 : ([47, 48, 49, 51] : List Nat).all (Fast.handles v6 12 values) = true := by decide +kernel
end C24Bank.F001
