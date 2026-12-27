import F144Start
namespace C24Bank.F144
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨51,11723515724413534208,291608076224606347,6⟩,11686923977441148928)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨48,11723515724413534208,289637751387631755,6⟩,11718449174832742400)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨54,11723515724413534208,307370674920403083,6⟩,11682983052885098496)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨34,11723515724413534208,289356293590790283,6⟩,11723515449535627264)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨43,11743983133364584448,288243570643611787,6⟩,11743980934341328896)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨40,11743983133364584448,288235874062217355,6⟩,11743980934341328896)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨46,11743983133364584448,288305143294767243,6⟩,11743982858486677504)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨34,11743983133364584448,288234791730458763,6⟩,11743982858486677504)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F144
