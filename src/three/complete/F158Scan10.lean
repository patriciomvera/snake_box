import F158Start
namespace C24Bank.F158
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,10025680380444541952,21392099040600203,6⟩,9448656678187697152)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨48,10025680380444541952,19421774203625611,6⟩,9953059836453192704)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨58,10025680380444541952,307370675378626699,6⟩,9377157635989570560)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨34,10025680380444541952,19140316406784139,6⟩,10025675982398030848)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨63,804771266815853568,13853072454602236043,6⟩,228310514512430080)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨58,804771266815853568,4917930793899171979,6⟩,156248522360882176)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨46,804771266815853568,4629770786491637899,6⟩,804749276583298048)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨36,10316373593922995200,18014742917456011,6⟩,10316355864297997312)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨34,10316373593922995200,18014691377848459,6⟩,10316369195876484096)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨46,10316373593922995200,18085042942156939,6⟩,10316351603690439680)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F158
