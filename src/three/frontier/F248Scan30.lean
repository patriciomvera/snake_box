import F248Start
namespace C24Bank.F248
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨34,5732571052819878912,4503963092156555,6⟩,5731440754866525184)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨46,5732571052819878912,4574314656465035,6⟩,1120880636345979904)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨45,5732534786116027392,4556447592513675,6⟩,5732532587092771840)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨46,5732534786116027392,4591631964602507,6⟩,1120844369642128384)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨40,5732534786116027392,4522362732052619,6⟩,5660470595008332800)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨12,5732534786116027392,4521263220428939,6⟩,5732534786116027392)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F248
