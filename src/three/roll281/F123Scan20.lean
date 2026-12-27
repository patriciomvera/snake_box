import F123Start
namespace C24Bank.F123
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨43,12835877070422671360,307383869785555083,6⟩,12835874871399415808)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨40,12835877070422671360,307376173204160651,6⟩,12835857279213371392)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨43,13484395416764022784,19153510813712523,6⟩,12907932465437343744)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨40,13484395416764022784,19145814232318091,6⟩,13412318031516794880)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
end C24Bank.F123
