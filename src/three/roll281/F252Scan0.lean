import F252Start
namespace C24Bank.F252
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨34,6849147101063156736,9007700157431947,6⟩,6848016803109803008)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨46,6849147101063156736,9078051721740427,6⟩,2237456684589257728)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨54,6849147101063156736,27022081487044747,6⟩,2236335182724731904)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨46,5714238912634029056,9095369029877899,6⟩,1102548496160130048)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨40,5714238912634029056,9026099797328011,6⟩,5642174721526334464)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨60,5714238912634029056,1161946504892547211,6⟩,1030495300168713216)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨12,5714238912634029056,9025000285704331,6⟩,5714238912634029056)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨46,5714236988488680448,9130484682489995,6⟩,1102546297136874496)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨40,5714236988488680448,9061215449940107,6⟩,5642174996404241408)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨60,5714236988488680448,1161981620545159307,6⟩,1030493376023364608)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F252
