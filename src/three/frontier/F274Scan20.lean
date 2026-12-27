import F274Start
namespace C24Bank.F274
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨34,2462126630184685568,4917931087495200907,6⟩,2462126630184685568)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨20,2462126716082982912,4917930795442667659,6⟩,2462126715812450304)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨45,2502605167945318400,4900039542230253707,6⟩,196759822269415424)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨40,2502605167945318400,4900005457369792651,6⟩,2502602968922062848)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨36,2502605167945318400,4900004426577641611,6⟩,2498101430878994432)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨12,2502605167945318400,4900004357858168971,6⟩,2502605167676882944)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨36,2502641434649169920,4899987109269504139,6⟩,2498137697582845952)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨34,2502641434649169920,4899987057729896587,6⟩,2502641434649169920)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F274
