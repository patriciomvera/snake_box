import F140Start
namespace C24Bank.F140
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨40,12393627379642138624,5498967471243,6⟩,12321567586580955136)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨46,12393627379642138624,74768200021131,6⟩,12393627104764231680)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨34,12393627379642138624,4416635712651,6⟩,12392501204857389056)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨57,2374315594085302272,1008806317940322443,6⟩,67907435861377024)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨63,2374315594085302272,10088063166719242379,6⟩,32443787852644352)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,2374315594085302272,866942929678151819,6⟩,2337723847112916992)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨43,2374315594085302272,864699925957488779,6⟩,2374313395062046720)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨57,11599665652358447104,504403159674826891,6⟩,9293257494134521856)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨48,11599665652358447104,360569446575681675,6⟩,11594599102777655296)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨40,11599665652358447104,360289071110598795,6⟩,11599663453335191552)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F140
