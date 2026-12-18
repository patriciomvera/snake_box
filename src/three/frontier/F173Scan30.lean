import F173Start
namespace C24Bank.F173
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨46,10272163624030307328,1157513065704497291,6⟩,10272158951105889280)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨40,10272163624030307328,1157443796471947403,6⟩,10272157026960540672)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨34,14955907906510521344,4503960944681099,6⟩,14954777608557167616)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨46,14955907906510521344,4574312508989579,6⟩,10344217490036622336)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨46,14955906824178762752,4591629817127051,6⟩,10344216407704863744)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨40,14955906824178762752,4522360584577163,6⟩,14883842633071068160)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F173
