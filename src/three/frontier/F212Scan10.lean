import F212Start
namespace C24Bank.F212
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨57,2927478777327916032,217580160223051915,6⟩,45172816753988608)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨60,2927478777327916032,1226386476754043019,6⟩,621618175928177664)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨40,2927478777327916032,73466071658823819,6⟩,2927454588072104960)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨24,2927478777327916032,73464972163973259,6⟩,2927478777294361600)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨57,3508993984601003008,1009932219663548555,6⟩,1202585826377077760)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨43,3508993984601003008,865825827680714891,6⟩,3508991785577747456)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨57,2356080176558773248,505529061398053003,6⟩,49672018334848000)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨60,2356080176558773248,1514335377929044107,6⟩,45715975531664384)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨40,2356080176558773248,361414972833824907,6⟩,2356060385349473280)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨24,2356080176558773248,361413873338974347,6⟩,2356080176525218816)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F212
