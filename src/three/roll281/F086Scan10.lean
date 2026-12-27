import F086Start
namespace C24Bank.F086
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨18,9944562741909913600,1176565402919293067,6⟩,9944562741842804736)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨34,10235044917875572736,1175439795069964427,6⟩,10235040519829061632)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨18,10235044935055179776,1175439503016644747,6⟩,10235044934988070912)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨51,10124144069113544704,1160521329246523531,6⟩,9511654519791157248)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨57,10124144069113544704,1302384717508694155,6⟩,9547681117753311232)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,9980028863857557504,1161084279199944843,6⟩,9367539314535170048)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨58,9980028863857557504,1447062855537971339,6⟩,9403563713440514048)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨34,9980028863857557504,1158832496566128779,6⟩,9980024190933139456)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨18,9980028863857557504,1158832479386521739,6⟩,9980028863786254336)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨45,10272164310174400512,1157460495033225355,6⟩,10272162111151144960)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F086
