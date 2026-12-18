import F159Start
namespace C24Bank.F159
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨18,14591767658803233792,5910975317581963,6⟩,14591767658736124928)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨57,14449903188209566720,220957857524261003,6⟩,13873440236882887680)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨58,14449903188209566720,365073045600116875,6⟩,9261752019365135360)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨40,14449903188209566720,76843768960032907,6⟩,14449878998953755648)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨34,14955907905420002304,4503961211019403,6⟩,14954777607466648576)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨46,14955907905420002304,4574312775327883,6⟩,10344217488946103296)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨46,14955906823088243712,4591630083465355,6⟩,10344216406614344704)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨40,14955906823088243712,4522360850915467,6⟩,14883842631980549120)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F159
