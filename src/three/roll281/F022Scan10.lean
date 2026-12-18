import F022Start
namespace C24Bank.F022
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,13906148305113456640,216210165593031883,6⟩,13905989838000095232)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨63,634596555599388672,12754194144797148363,6⟩,21966266641162240)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨53,634596555599388672,3539829307197113547,6⟩,598004671185952768)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨45,634596555599388672,3530857292314461387,6⟩,634453481648816128)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨29,634596555599388672,3530822108479243467,6⟩,634596553449799680)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨63,625624541253607424,15060037154010842315,6⟩,12994252295380992)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,625624541253607424,5854679515665548491,6⟩,588469844327800832)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨53,9839989310133116928,1238489897610790091,6⟩,9803397425719681024)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨54,9839989310133116928,1247497096865531083,6⟩,9802834613207310336)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨36,9839989310133116928,1229482767075525835,6⟩,9839989172694163456)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F022
