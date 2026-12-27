import F248Start
namespace C24Bank.F248
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨57,5512546011459097600,149463215320891531,6⟩,4936083060132418560)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨51,5368430806203110400,8162777012142219,6⟩,4755941256880722944)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨58,5368430806203110400,294141353350168715,6⟩,180279637358679040)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨34,5368430806203110400,5910994378326155,6⟩,5368426133278692352)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨18,5368430806203110400,5910977198719115,6⟩,5368430806136001536)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨57,5226566335592666112,220957859405398155,6⟩,4650103384265987072)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨58,5226566335592666112,365073047481254027,6⟩,38415166748234752)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨40,5226566335592666112,76843770841170059,6⟩,5226542146336855040)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨24,5226566335592666112,76842671346319499,6⟩,5226566335525557248)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨58,760597493699580928,6057341501500850315,6⟩,183006443375694848)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F248
