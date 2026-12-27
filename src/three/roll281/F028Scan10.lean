import F028Start
namespace C24Bank.F028
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨43,1222082108845195264,720584740263968971,6⟩,1221936973310328832)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨48,1501032606858477568,144959616797655243,6⟩,1495403107324264448)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨51,1501032606858477568,146929941634629835,6⟩,1463877909932670976)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨53,1501032606858477568,153685341075685579,6⟩,1460500072773189632)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨40,1512528000926875648,144118490402406603,6⟩,1512506010694320128)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨43,1512528000926875648,144126186983801035,6⟩,1512382865392009216)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨45,1512528000926875648,144152575262867659,6⟩,1512369533813522432)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
end C24Bank.F028
