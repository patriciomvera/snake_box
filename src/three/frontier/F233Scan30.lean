import F233Start
namespace C24Bank.F233
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨46,5259677080228200448,72133463309844619,6⟩,647990786922905600)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨34,5259677080228200448,72063111745536139,6⟩,5258550905443450880)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨10,5259677080228200448,72063094565667979,6⟩,5259677080228200448)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨45,5259650640409527296,72111473077289099,6⟩,5259650502970573824)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨46,5259650640409527296,72146657449377931,6⟩,647964347104232448)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨36,5259650640409527296,72076357424677003,6⟩,5255146628465296384)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F233
