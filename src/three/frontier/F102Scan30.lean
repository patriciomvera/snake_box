import F102Start
namespace C24Bank.F102
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨43,12177170940809183232,72069690024837259,6⟩,11600710188505759744)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨45,12177170940809183232,72096078303903883,6⟩,9871327794156535808)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨43,12177206108001402880,72071889048092811,6⟩,11600745355697979392)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨34,12177206108001402880,72063110134939787,6⟩,12176079933216653312)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨45,12177179668182728704,72111471466692747,6⟩,9871336521530081280)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨36,12177179668182728704,72076355814080651,6⟩,12172675656238497792)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F102
