import Early452
import F241Step0HereDef
namespace C24Bank.F241
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at0_12 : ([48, 49, 51, 53] : List Nat).all (Fast.handles v0 12 values) = true := by decide +kernel
end C24Bank.F241
