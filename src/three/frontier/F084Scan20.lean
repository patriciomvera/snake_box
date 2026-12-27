import F084Start
namespace C24Bank.F084
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨51,721472265931456512,5820902518644854923,6⟩,144448563674611712)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,730197973029355520,5785999621532733579,6⟩,153174270772510720)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨48,730197973029355520,5784029296695758987,6⟩,729635023075934208)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨34,730197973029355520,5783747838898917515,6⟩,730193574982844416)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨18,730197973029355520,5783747821719310475,6⟩,730197972962246656)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨36,732731179100536832,5782622265409589387,6⟩,732731041661583360)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨34,732731179100536832,5782622213869981835,6⟩,732726781054025728)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨18,732731264999620608,5782621921816662155,6⟩,732731264932511744)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F084
