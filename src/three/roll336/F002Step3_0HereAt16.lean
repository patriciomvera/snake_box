import Early452
import F002Step3_0HereDef
namespace C24Bank.F002
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at3_0_16 : ([58, 59, 62, 63] : List Nat).all (Fast.handles v3_0 11 values) = true := by decide +kernel
end C24Bank.F002
