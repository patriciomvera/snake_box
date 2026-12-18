import F167Start
namespace C24Bank.F167
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨53,1231549179916190720,9844868786136588427,6⟩,1226482492896445440)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨48,5850272055581213696,580119927705346187,6⟩,5773710861915915264)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨54,5850272055581213696,597852851238117515,6⟩,1234082162644354048)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨34,5850272055581213696,579838469908504715,6⟩,5850267382656795648)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨18,5850272055581213696,579838452728897675,6⟩,5850272055577019392)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨48,5859279272016086016,579556977751924875,6⟩,5782718078350787584)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨53,5859279272016086016,588282702029955211,6⟩,5854775534949762048)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨54,5841546348483314688,632755748350238859,6⟩,1225356455546455040)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨53,5841546348483314688,623748549095497867,6⟩,5837042611416990720)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨40,5906207510621323264,576475046659268747,6⟩,5834132324397350912)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F167
