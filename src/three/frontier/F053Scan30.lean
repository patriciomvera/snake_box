import F053Start
namespace C24Bank.F053
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨43,12177311403823079424,72069689823477963,6⟩,11600709914031300608)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨45,12177311403823079424,72096078102544587,6⟩,9871327519682068480)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨43,12177346571015299072,72071888846733515,6⟩,11600745081223520256)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨34,12177346571015299072,72063109933580491,6⟩,12176220671108456448)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨45,12177320131196624896,72111471265333451,6⟩,9871336247055613952)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨36,12177320131196624896,72076355612721355,6⟩,12172816394130300928)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F053
