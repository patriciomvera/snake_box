import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨53,12285889465739640832,14918174843912331,6⟩,9944017522065932288)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨60,12285889465739640832,1158832480196018315,6⟩,9980028864339902464)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨36,12285889465739640832,5911044308648075,6⟩,12285871461236736000)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨57,12150780446109597696,217580158075584651,6⟩,9268474485535670272)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨60,12150780446109597696,1226386474606575755,6⟩,9844919844709859328)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨40,12150780446109597696,73466069511356555,6⟩,12150756256853786624)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨24,12150780446109597696,73464970016505995,6⟩,12150780446076043264)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨57,3508923616393691136,1009932217516081291,6⟩,1202515458169765888)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨63,3508923616393691136,10089189066295001227,6⟩,1167051810161033216)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,3508923616393691136,865825825533247627,6⟩,3508921417370435584)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F120
