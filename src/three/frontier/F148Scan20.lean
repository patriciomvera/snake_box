import F148Start
namespace C24Bank.F148
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨58,16897593075864437760,294141350932164747,6⟩,11709441907020006400)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨34,16897593075864437760,5910991960322187,6⟩,16897588402940019712)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨18,16897593075864437760,5910974780715147,6⟩,16897593075797328896)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨57,16755728605270770688,220957856987394187,6⟩,13873422644696843264)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨58,16755728605270770688,365073045063250059,6⟩,11567577436426339328)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨40,16755728605270770688,76843768423166091,6⟩,16755722008201004032)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨34,17261750914667250688,4503960674152587,6⟩,17260620616713896960)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨46,17261750914667250688,4574312238461067,6⟩,12650060498193351680)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F148
