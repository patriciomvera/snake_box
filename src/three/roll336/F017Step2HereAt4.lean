import Early452
import F017Step2HereDef
namespace C24Bank.F017
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem at2_4 : ([41, 43, 44, 45] : List Nat).all (Fast.handles v2 12 values) = true := by decide +kernel
end C24Bank.F017
