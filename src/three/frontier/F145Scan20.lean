import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨43,11599586470446497792,360301164614430859,6⟩,11599584271423242240)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨46,11599586470446497792,360362737265586315,6⟩,11599586195568590848)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨34,11599586470446497792,360292385701277835,6⟩,11599586195568590848)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨10,11599586470446497792,360292368521409675,6⟩,11599586470446497792)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨51,16771491272591672320,75153819067003019,6⟩,16159001723269284864)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨53,16771491272591672320,81909218508058763,6⟩,14429619328917963776)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨51,16762484056156800000,75716769020424331,6⟩,16149994506834412544)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨54,16762484056156800000,91479367716221067,6⟩,12114768965828346880)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨34,16762484056156800000,73464986386608267,6⟩,16762479383232381952)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨18,16762484056156800000,73464969207001227,6⟩,16762484056152605696)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F145
