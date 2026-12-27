import Early452
import F089Step0HereDef
namespace C24Bank.F089
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at0_12 : ([51, 54, 55, 59] : List Nat).all (Fast.handles v0 12 values) = true := by decide +kernel
end C24Bank.F089
