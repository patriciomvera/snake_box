import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨36,16901511752250818560,4503668700267659,6⟩,16901493747747913728)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨63,634738665332932608,12682136551027688587,6⟩,22249116010545152)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨57,634738665332932608,3602879702248768651,6⟩,57712764052832256)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨53,634738665332932608,3467771713427653771,6⟩,598146780919496704)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨45,634738665332932608,3458799698545001611,6⟩,634736328870723584)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨63,769881838526136320,14987979560241382539,6⟩,157392289203748864)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,769881838526136320,5782621921896088715,6⟩,732726866718228480)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨53,9983965132429983744,1166432303841330315,6⟩,9947373248016547840)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨54,9983965132429983744,1175439503096071307,6⟩,9946810160622075904)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨48,9983965132429983744,1157706579563299979,6⟩,9982276282569719808)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F090
