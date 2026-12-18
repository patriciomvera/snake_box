import F033Start
namespace C24Bank.F033
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨60,68878029752115200,1945555042379514059,6⟩,64356837938700288)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨48,68878029752115200,792915012749377739,6⟩,63248530217902080)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨40,68878029752115200,792634637284294859,6⟩,68856039519559680)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨24,68878029752115200,792633537789444299,6⟩,68878029752115200)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨60,60118220630401024,4179340457555280075,6⟩,55597028816986112)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨53,60118220630401024,3035426152203174091,6⟩,19585686543015936)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨45,60118220630401024,3026454137320521931,6⟩,59959753517039616)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨48,1212793434632626176,721420368664871115,6⟩,1207163935098413056)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨53,1212793434632626176,730146092942901451,6⟩,1172260900545241088)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨40,1222045824980361216,720579242269622475,6⟩,1222023834747805696)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F033
