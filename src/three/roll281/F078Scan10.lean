import F078Start
namespace C24Bank.F078
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨63,2374280409683853312,10088063165662285963,6⟩,32408603451195392)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨51,2374280409683853312,866942928621195403,6⟩,2337688662711468032)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨43,2374280409683853312,864699924900532363,6⟩,2374278210660597760)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨63,2502641795156934656,14123288431786250379,6⟩,160769988924276736)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨54,2502641795156934656,4917930793440956555,6⟩,2462109123628498944)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,11723480540041445376,291608076224614539,6⟩,11686888793069060096)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨48,11723480540041445376,289637751387639947,6⟩,11718413990460653568)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨54,11723480540041445376,307370674920411275,6⟩,11682947868513009664)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨34,11723480540041445376,289356293590798475,6⟩,11723480265163538432)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,11744018317736673280,288243570643619979,6⟩,11744016118713417728)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F078
