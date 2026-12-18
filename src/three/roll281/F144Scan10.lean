import F144Start
namespace C24Bank.F144
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨40,16933255804002238464,5497910506635,6⟩,16933253604978982912)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨46,16933255804002238464,74767143056523,6⟩,12321569510696943616)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨34,16933255804002238464,4415578748043,6⟩,16932129629217488896)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨57,2374315594055942144,1008806316883357835,6⟩,67907435865571328)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨63,2374315594055942144,10088063165662277771,6⟩,32443787823284224)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,2374315594055942144,866942928621187211,6⟩,2337723847083556864)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨43,2374315594055942144,864699924900524171,6⟩,2374313395032686592)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨63,2502606610784845824,14123288431786242187,6⟩,160734804552187904)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨54,2502606610784845824,4917930793440948363,6⟩,2462073939256410112)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨46,2502606610784845824,4899986763675644043,6⟩,2502606335906938880)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F144
