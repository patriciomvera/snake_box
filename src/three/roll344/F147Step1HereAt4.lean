import Early452
import F147Step1HereDef
namespace C24Bank.F147
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at1_4 : ([38, 40, 41, 43] : List Nat).all (Fast.handles v1 12 values) = true := by decide +kernel
end C24Bank.F147
