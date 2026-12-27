import F269Start
namespace C24Bank.F269
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨46,6989059337141358592,72133462705864843,6⟩,2377373043836063744)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨34,6989059337141358592,72063111141556363,6⟩,6987933162356609024)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨45,6989032897322680320,72111472473309323,6⟩,4683189750670032896)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨46,6989032897322680320,72146656845398155,6⟩,2377346604017385472)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨36,6989032897322680320,72076356820697227,6⟩,6984528885378449408)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨12,6989032897322680320,72076288101224587,6⟩,6989032897322680320)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F269
