import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,2374033019567866880,939000522592006283,6⟩,2337441272595481600)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨43,2374033019567866880,936757518871343243,6⟩,2374030820544611328)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨27,2374033019567866880,936748722912538763,6⟩,2374033019567866880)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨63,2358208848355132416,14195346025757061259,6⟩,16337042122474496)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨54,2358208848355132416,4989988387411767435,6⟩,2317676176826696704)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨46,2358208848355132416,4972044357646463115,6⟩,2358208573477225472)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨51,11579399436960269312,363665670195425419,6⟩,11542807689987884032)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨54,11579399436960269312,379428268891222155,6⟩,11538866765431833600)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨34,11579399436960269312,361413887561609355,6⟩,11579399162082362368)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨18,11579399436960269312,361413870382002315,6⟩,11579399436956075008)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F145
