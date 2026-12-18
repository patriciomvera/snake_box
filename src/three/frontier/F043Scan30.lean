import F043Start
namespace C24Bank.F043
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨43,12177311403419639808,72069690024804555,6⟩,11600709913627860992)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨45,12177311403419639808,72096078303871179,6⟩,9871327519278628864)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨43,12177346570611859456,72071889048060107,6⟩,11600745080820080640)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨34,12177346570611859456,72063110134907083,6⟩,12176220670705016832)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨45,12177320130793185280,72111471466660043,6⟩,9871336246652174336)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨36,12177320130793185280,72076355814047947,6⟩,12172816393726861312)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F043
