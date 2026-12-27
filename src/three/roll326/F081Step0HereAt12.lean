import Early452
import F081Step0HereDef
namespace C24Bank.F081
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at0_12 : ([53, 55, 56, 57] : List Nat).all (Fast.handles v0 12 values) = true := by decide +kernel
end C24Bank.F081
