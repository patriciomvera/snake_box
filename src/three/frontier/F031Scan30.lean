import F031Start
namespace C24Bank.F031
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨40,999530853637029888,2305896889041567947,6⟩,927468861552590848)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨36,999530853637029888,2305895858249416907,6⟩,995027254009659392)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨43,999523225775112192,2306027730925273291,6⟩,423058075425177600)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨40,999522126263484416,2305881495878779083,6⟩,927460134179045376)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨43,999522126263484416,2305889192460173515,6⟩,423056975913549824)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨36,999531953148657664,2305878403502325963,6⟩,995028353521287168)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F031
