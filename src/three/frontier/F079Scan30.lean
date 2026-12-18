import F079Start
namespace C24Bank.F079
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨54,16755693420804308992,94857067436757131,6⟩,12107978330475855872)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨36,16755693420804308992,76842737646751883,6⟩,16755693008487448576)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨43,16788856959240765440,72069688951099531,6⟩,16212396206937341952)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨45,16788856959240765440,72096077230166155,6⟩,14483013812588118016)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨43,16788892126432985088,72071887974355083,6⟩,16212431374129561600)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨34,16788892126432985088,72063109061202059,6⟩,16787765951648235520)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F079
