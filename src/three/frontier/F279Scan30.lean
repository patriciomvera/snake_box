import F279Start
namespace C24Bank.F279
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨43,4682653378242940928,216187078080233611,6⟩,4682653378242940928)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨46,4682653378242940928,216248650731389067,6⟩,70967084937646080)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨34,4682653378242940928,216178299167080587,6⟩,4681527203458191360)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨10,4682653378242940928,216178281987212427,6⟩,4682653378242940928)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨45,4682626938424263680,216226660498833547,6⟩,4682626800985310208)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨46,4682626938424263680,216261844870922379,6⟩,70940645118968832)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
def v36 : State × Nat := (⟨36,4682626938424263680,216191544846221451,6⟩,4678122926480032768)
theorem scan36 : (Fast.scan 12 v36.1 v36.2).all values.contains = true := by decide +kernel
def v37 : State × Nat := (⟨12,4682626938424263680,216191476126748811,6⟩,4682626938155828224)
theorem scan37 : (Fast.scan 12 v37.1 v37.2).all values.contains = true := by decide +kernel
end C24Bank.F279
