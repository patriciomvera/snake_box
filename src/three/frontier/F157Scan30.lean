import F157Start
namespace C24Bank.F157
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨36,14449903188146652160,76842738183610507,6⟩,14449885183643747328)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨43,14483084318769153024,72069689487958155,6⟩,13906623566465729536)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨43,14483013932845105152,72071888511213707,6⟩,13906553180541681664)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨46,14483013932845105152,72133461162369163,6⟩,9871327639539810304)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨34,14483013932845105152,72063109598060683,6⟩,14481887758060355584)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨10,14483013932845105152,72063092418192523,6⟩,14483013932845105152)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
def v36 : State × Nat := (⟨46,14483022677398520832,72146655301902475,6⟩,9871336384093225984)
theorem scan36 : (Fast.scan 12 v36.1 v36.2).all values.contains = true := by decide +kernel
def v37 : State × Nat := (⟨36,14483022677398520832,72076355277201547,6⟩,14478518665454289920)
theorem scan37 : (Fast.scan 12 v37.1 v37.2).all values.contains = true := by decide +kernel
end C24Bank.F157
