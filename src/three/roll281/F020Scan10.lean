import F020Start
namespace C24Bank.F020
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨43,5833763731375398912,720584736589759691,6⟩,5833622993887043584)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨60,4674060439048429568,3602879702013854923,6⟩,57853228807626752)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨63,4674060439048429568,11673330234261783755,6⟩,26204883966238720)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨53,4674060439048429568,2458965396661748939,6⟩,4633527904961044480)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨45,4674060439048429568,2449993381779096779,6⟩,4673901971935068160)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨48,15047855890091745280,144959613123445963,6⟩,15042226390557532160)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨51,15047855890091745280,146929937960420555,6⟩,15010701193165938688)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨53,15047855890091745280,153685337401476299,6⟩,15007323356004360192)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨40,15059351284160143360,144118486728197323,6⟩,15059333691974098944)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,15059351284160143360,144126183309591755,6⟩,15059210546671788032)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F020
