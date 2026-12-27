import F175Start
namespace C24Bank.F175
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨48,1945659562640016384,64457770205749387,6⟩,1873601968602088448)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨58,1945659562640016384,352406671380750475,6⟩,1297136818185044992)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨34,1945659562640016384,64176312408907915,6⟩,1945655164593505280)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨18,1945659562640016384,64176295229300875,6⟩,1945659562572907520)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨60,792949180372091904,5827657918356430987,6⟩,720873994148119552)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨58,792949180372091904,4962966789901295755,6⟩,144426435917120512)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨46,792949180372091904,4674806782493761675,6⟩,792927190139536384)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨30,792949180372091904,4674736414823325835,6⟩,792949180304983040)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨36,2234100976305046528,63050738919579787,6⟩,2234083384119002112)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨34,2234100976305046528,63050687379972235,6⟩,2234096578258535424)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F175
