import Early452
import F109Step0HereDef
namespace C24Bank.F109
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at0_8 : ([44, 45, 48, 49] : List Nat).all (Fast.handles v0 12 values) = true := by decide +kernel
end C24Bank.F109
