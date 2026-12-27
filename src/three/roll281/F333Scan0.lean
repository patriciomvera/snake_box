import F333Start
namespace C24Bank.F333
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨18,1185983217965993984,9943947979499274379,6⟩,1184857318054957056)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨10,1185983217965993984,9943947979499013259,6⟩,1185978819919482880)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨20,33061713358357504,9943947979701387403,6⟩,28558113724695552)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨12,33061713358357504,9943947979700342923,6⟩,33044121172313088)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨60,33061713358357504,11096869484307185803,6⟩,28540521544942592)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
end C24Bank.F333
