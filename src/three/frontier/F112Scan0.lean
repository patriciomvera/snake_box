import F112Start
namespace C24Bank.F112
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨63,68737567678267392,10016005572429660299,6⟩,32708770659303424)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,68737567678267392,794885335388569739,6⟩,31582870752460800)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨43,68737567678267392,792642331667906699,6⟩,68733169631756288)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨63,61955779421274112,11745387829339930763,6⟩,25926982402310144)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨53,61955779421274112,2531022991739895947,6⟩,21423245333889024)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨45,61955779421274112,2522050976857243787,6⟩,61938049796276224)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨29,61955779421274112,2522015793022025867,6⟩,61955779419176960)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨51,9283111201371324416,218987533038567563,6⟩,9245956504445517824)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨53,9283111201371324416,225742932479623307,6⟩,9242578667283939328)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨43,9294326219974639616,216183778387738763,6⟩,9294321821928128512)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F112
