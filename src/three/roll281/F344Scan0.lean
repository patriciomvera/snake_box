import F344Start
namespace C24Bank.F344
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨34,1658748530821698560,9268408533492203659,6⟩,1657618232868344832)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨46,1658748530821698560,9268478885056512139,6⟩,1658744132775187456)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨46,505825943883088896,9268496202364649611,6⟩,505821545836577792)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨40,505825943883088896,9268426933132099723,6⟩,433761752775394304)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨60,505825943883088896,10421347338227318923,6⟩,433768349576725504)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨12,505825943883088896,9268425833620476043,6⟩,505825943614653440)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨46,505824019737740288,9268531318017261707,6⟩,505819346813322240)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨40,505824019737740288,9268462048784711819,6⟩,433762027653301248)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨60,505824019737740288,10421382453879931019,6⟩,433766425431376896)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨12,505824019737740288,9268460949273088139,6⟩,505824019469304832)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F344
