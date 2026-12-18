import F025Start
namespace C24Bank.F025
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨53,57009903422676992,3828059683332048075,6⟩,20418019009241088)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨45,57009903422676992,3819087668449395915,6⟩,56866829472104448)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨29,57009903422676992,3819052484614177995,6⟩,57009901239533568)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨53,9262402657956405248,1526720273745724619,6⟩,9225810773542969344)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨54,9262402657956405248,1535727473000465611,6⟩,9226373860937441280)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨36,9262402657956405248,1517713143210460363,6⟩,9262402520517451776)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨20,9262402657956405248,1517713074492032203,6⟩,9262402657954308096)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨45,9289389071349587968,1513262251421746379,6⟩,9289245997399015424)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨36,9289389071349587968,1513227135769134283,6⟩,9289388933910634496)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨29,9289424323903234048,1513209475668919499,6⟩,9289424321720090624)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F025
