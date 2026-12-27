import F273Start
namespace C24Bank.F273
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨53,2344258176236392448,374080246397304971,6⟩,2386232562683904)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨54,2344258176236392448,383087445652045963,6⟩,2308229104335327232)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨36,2344258176236392448,365073115862040715,6⟩,2344240171733487616)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨20,2344258176236392448,365073047143612555,6⟩,2344258175961665536)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨43,2376282620627521536,360300067166388363,6⟩,2376282620627521536)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨45,2376282620627521536,360326455445454987,6⟩,70439473974874112)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨45,2376220979256885248,360341848608243851,6⟩,70377832604237824)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨46,2376220979256885248,360377032980332683,6⟩,2376220704378978304)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨36,2376220979256885248,360306732955631755,6⟩,2371716967312654336)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨12,2376220979256885248,360306664236159115,6⟩,2376220978988449792)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F273
