import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨36,6955948592442119168,76842739693551755,6⟩,6955930587939214336)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨20,6955948592442119168,76842670975123595,6⟩,6955948592435827712)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨43,6989094538693579776,72069690997899403,6⟩,6989094538693579776)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨45,6989094538693579776,72096079276966027,6⟩,4683251392040932352)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨43,6989059337141620736,72071890021154955,6⟩,6989059337141620736)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨46,6989059337141620736,72133462672310411,6⟩,2377373043836325888)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
def v36 : State × Nat := (⟨34,6989059337141620736,72063111108001931,6⟩,6987933162356871168)
theorem scan36 : (Fast.scan 12 v36.1 v36.2).all values.contains = true := by decide +kernel
def v37 : State × Nat := (⟨10,6989059337141620736,72063093928133771,6⟩,6989059337141620736)
theorem scan37 : (Fast.scan 12 v37.1 v37.2).all values.contains = true := by decide +kernel
def v38 : State × Nat := (⟨45,6989032897322943488,72111472439754891,6⟩,4683189750670296064)
theorem scan38 : (Fast.scan 12 v38.1 v38.2).all values.contains = true := by decide +kernel
def v39 : State × Nat := (⟨46,6989032897322943488,72146656811843723,6⟩,2377346604017648640)
theorem scan39 : (Fast.scan 12 v39.1 v39.2).all values.contains = true := by decide +kernel
end C24Bank.F278
