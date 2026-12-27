import Early452
import F005Step0HereDef
namespace C24Bank.F005
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at0_12 : ([52, 53, 54, 55] : List Nat).all (Fast.handles v0 12 values) = true := by decide +kernel
end C24Bank.F005
