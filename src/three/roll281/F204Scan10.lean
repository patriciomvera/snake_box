import F204Start
namespace C24Bank.F204
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨20,3062587796941180928,5910977800601739,6⟩,3062587796939083776)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨57,2927478777328963584,217580160285966475,6⟩,45172816755036160)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨60,2927478777328963584,1226386476816957579,6⟩,621618175929225216)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨40,2927478777328963584,73466071721738379,6⟩,2927454588073152512)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨53,4252100842363031552,64176297978658955,6⟩,1945694745754865664)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨53,3099179269035659264,32651100587065483,6⟩,792773172427493376)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨60,3099179269035659264,1176565405939171467,6⟩,721261073597992960)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨36,3099179269035659264,23643970051801227,6⟩,3099161539410661376)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨20,3099179269035659264,23643901333373067,6⟩,3099179269033562112)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨36,4261037604154118144,19140645302337675,6⟩,4261019874529120256)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F204
