import F112Start
namespace C24Bank.F112
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨43,12177170941212622848,72069689823510667,6⟩,11600710188909199360)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨45,12177170941212622848,72096078102577291,6⟩,9871327794559975424)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨43,12177206108404842496,72071888846766219,6⟩,11600745356101419008)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨34,12177206108404842496,72063109933613195,6⟩,12176079933620092928)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨45,12177179668586168320,72111471265366155,6⟩,9871336521933520896)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨36,12177179668586168320,72076355612754059,6⟩,12172675656641937408)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F112
