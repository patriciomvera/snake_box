import F102Start
namespace C24Bank.F102
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨63,68737567140610048,10016005572630986891,6⟩,32708770121646080)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,68737567140610048,794885335589896331,6⟩,31582870214803456)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨43,68737567140610048,792642331869233291,6⟩,68733169094098944)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨27,68737567140610048,792633535910428811,6⟩,68737567140610048)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨63,61955779554705408,11745387829541257355,6⟩,25926982535741440)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,61955779554705408,2531022991941222539,6⟩,21423245467320320)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨45,61955779554705408,2522050977058570379,6⟩,61938049929707520)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨51,9283111200967884800,218987533239894155,6⟩,9245956504042078208)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨53,9283111200967884800,225742932680949899,6⟩,9242578666880499712)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨43,9294326219571200000,216183778589065355,6⟩,9294321821524688896)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F102
