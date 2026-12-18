import F167Start
namespace C24Bank.F167
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨18,1203115792041772032,865817029066924171,6⟩,1203115792037577728)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨40,1221340197272420352,864696626717958283,6⟩,1221320406063120384)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨46,1221340197272420352,864765895950508171,6⟩,1221322330208468992)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨34,1221340197272420352,864695544386199691,6⟩,1221339922394513408)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨10,1221340197272420352,864695527206331531,6⟩,1221340197272420352)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨60,87564504746165248,15564440312897118347,6⟩,10985718894822400)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,87564504746165248,14429533206799753355,6⟩,81934730329850880)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨46,87564504746165248,14411589177034449035,6⟩,87542239635702784)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨30,87564504746165248,14411518809364013195,6⟩,87564504741970944)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨54,1231549179916190720,9853875985391329419,6⟩,1225919405499876352)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F167
