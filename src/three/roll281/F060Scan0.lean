import F060Start
namespace C24Bank.F060
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨48,14694097272184832,14627973065749840075,6⟩,9064597737971712)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨40,14694097272184832,14627692690284757195,6⟩,14672107039629312)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨24,14694097272184832,14627691590789906635,6⟩,14694097272184832)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨48,5687997545848832,14556478421665333451,6⟩,58498011635712)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨53,5687997545848832,14565204145943363787,6⟩,1184260477427712)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨40,14940387893583872,14555637295270084811,6⟩,14918397661028352)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨45,14940387893583872,14555671380130545867,6⟩,14922658268577792)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨24,14976671223652352,14555633996785533131,6⟩,14976671223652352)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨29,14976671223652352,14555633997305626827,6⟩,14976671221547008)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨48,85629072808353792,14415177983356584139,6⟩,9067879143055360)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F060
