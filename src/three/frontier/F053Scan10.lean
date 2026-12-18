import F053Start
namespace C24Bank.F053
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,9294466682585096192,216210166666772683,6⟩,9294308215471734784)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨63,634600951498416128,12754194145870889163,6⟩,21970664687673344)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨53,634600951498416128,3539829308270854347,6⟩,598009067084980224)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨45,634600951498416128,3530857293388202187,6⟩,634457877547843584)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨29,634600951498416128,3530822109552984267,6⟩,634600951496310784)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨53,9839993706032144384,1238489898684530891,6⟩,9803401821618708480)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,9839993706032144384,1247497097939271883,6⟩,9802839009106337792)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨36,9839993706032144384,1229482768149266635,6⟩,9839993568593190912)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨20,9839993706032144384,1229482699430838475,6⟩,9839993706030047232)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨45,9866980119425327104,1225031876360552651,6⟩,9866837045474754560)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F053
