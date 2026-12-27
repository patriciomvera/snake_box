import F243Start
namespace C24Bank.F243
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨43,4682653378039517184,216187078482886795,6⟩,4682653378039517184)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨46,4682653378039517184,216248651134042251,6⟩,70967084734222336)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨34,4682653378039517184,216178299569733771,6⟩,4681527203254767616)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨10,4682653378039517184,216178282389865611,6⟩,4682653377972408320)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨45,4682626938220839936,216226660901486731,6⟩,4682626800781886464)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨46,4682626938220839936,216261845273575563,6⟩,70940644915545088)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
def v36 : State × Nat := (⟨36,4682626938220839936,216191545248874635,6⟩,4678122926276609024)
theorem scan36 : (Fast.scan 12 v36.1 v36.2).all values.contains = true := by decide +kernel
def v37 : State × Nat := (⟨12,4682626938220839936,216191476529401995,6⟩,4682626938220839936)
theorem scan37 : (Fast.scan 12 v37.1 v37.2).all values.contains = true := by decide +kernel
end C24Bank.F243
