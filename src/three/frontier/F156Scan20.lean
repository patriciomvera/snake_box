import F156Start
namespace C24Bank.F156
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨51,9417690307383787520,291608076761473163,6⟩,9381098560411402240)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨48,9417690307383787520,289637751924498571,6⟩,9412623757802995712)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨54,9417690307383787520,307370675457269899,6⟩,9377157635855351808)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨34,9417690307383787520,289356294127657099,6⟩,9417690032505880576)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨43,9438157716334837760,288243571180478603,6⟩,9438155517311582208)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨40,9438157716334837760,288235874599084171,6⟩,9438137925125537792)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨46,9438157716334837760,288305143831634059,6⟩,9438139849270886400)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨34,9438157716334837760,288234792267325579,6⟩,9438157441456930816)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F156
