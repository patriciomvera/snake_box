import F088Start
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,5833586983543242752,720613323976000651,6⟩,5833569253918244864)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨60,87595291878883328,15564440312393811083,6⟩,11016505759105024)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨54,87595291878883328,14429533206296446091,6⟩,81965517462568960)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨60,96567306224664576,13258597303180117131,6⟩,19988520104886272)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨53,96567306224664576,12114682997828011147,6⟩,91500619202822144)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨45,96567306224664576,12105710982945358987,6⟩,96547377576411136)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨29,96567306224664576,12105675799110141067,6⟩,96567305954131968)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨54,1231509597230989312,9853875984888022155,6⟩,1225879822814674944)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨53,1231509597230989312,9844868785633281163,6⟩,1226442910209146880)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨48,8156075482109968384,580119927202038923,6⟩,8079514288444669952)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F088
