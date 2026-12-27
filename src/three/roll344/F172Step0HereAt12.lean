import Early452
import F172Step0HereDef
namespace C24Bank.F172
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at0_12 : ([51, 55, 56, 57] : List Nat).all (Fast.handles v0 12 values) = true := by decide +kernel
end C24Bank.F172
