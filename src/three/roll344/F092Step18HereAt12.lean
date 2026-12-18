import Early452
import F092Step18HereDef
namespace C24Bank.F092
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at18_12 : ([51, 53, 56, 57] : List Nat).all (Fast.handles v18 12 values) = true := by decide +kernel
end C24Bank.F092
