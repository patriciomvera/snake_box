import F031Start
namespace C24Bank.F031
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨43,350599297082064896,2449969196163940555,6⟩,350454161547198464)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨54,940301261759315968,2337368210363400395,6⟩,939175361852473344)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨48,940301261759315968,2319635286830629067,6⟩,867117767814545408)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨36,940301261759315968,2319353880573395147,6⟩,940283669573271552)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨20,940301261759315968,2319353811854966987,6⟩,940301261759315968)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨54,938331005642866688,2368893407754993867,6⟩,937205105736024064)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨51,938331005642866688,2353130809059197131,6⟩,360744353432600576)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨48,956063929175638016,2315694637156679883,6⟩,882880435230867456)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨51,956063929175638016,2317664961993654475,6⟩,378477276965371904)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨36,958597135246557184,2314850418384978123,6⟩,958579543060512768)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F031
