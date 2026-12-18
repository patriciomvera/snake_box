import Early452
import F002Step3HereDef
namespace C24Bank.F002
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at3_12 : ([51, 55, 56, 57] : List Nat).all (Fast.handles v3 12 values) = true := by decide +kernel
end C24Bank.F002
