import F022Start
namespace C24Bank.F022
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨36,16755847080099979264,76842737445389515,6⟩,16755829350474981376)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨20,16755847080099979264,76842668726961355,6⟩,16755847080097882112)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨43,16788997424397950976,72069688749737163,6⟩,16212395934606172160)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨45,16788997424397950976,72096077028803787,6⟩,14483013540256940032)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨45,16789006151771496448,72111470191592651,6⟩,14483022267630485504)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨36,16789006151771496448,72076354538980555,6⟩,16784502414705172480)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F022
