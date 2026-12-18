import F148Start
namespace C24Bank.F148
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨34,12322498529531528192,23643915493093515,6⟩,12322494131485017088)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨18,12322498529531528192,23643898313486475,6⟩,12322498529464419328)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨63,3101307940926391296,13857576053688545419,6⟩,219004179409273856)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨58,3101307940926391296,4922434392985481355,6⟩,2452785196471419904)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨46,3101307940926391296,4634274385577947275,6⟩,3101303542879880192)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨34,12612910336753009664,22518290464157835,6⟩,12612905938706498560)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨46,12612910336753009664,22588642028466315,6⟩,12612905938706498560)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨51,17041708281120424960,7599824640716939,6⟩,16429218731798037504)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨57,17041708281120424960,149463212902887563,6⟩,14159402320546497536)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨51,16897593075864437760,8162774594138251,6⟩,16285103526542050304)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F148
