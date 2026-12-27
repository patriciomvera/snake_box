import Early452
import F011Step9HereDef
namespace C24Bank.F011
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at9_12 : ([50, 51, 54, 56] : List Nat).all (Fast.handles v9 12 values) = true := by decide +kernel
end C24Bank.F011
