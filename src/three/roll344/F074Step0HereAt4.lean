import Early452
import F074Step0HereDef
namespace C24Bank.F074
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at0_4 : ([40, 41, 42, 43] : List Nat).all (Fast.handles v0 12 values) = true := by decide +kernel
end C24Bank.F074
