import F248Start
namespace C24Bank.F248
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨46,760597493699580928,5769181494093316235,6⟩,760592820775162880)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨57,616551574839497728,1373597889035534475,6⟩,39525673559397376)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨58,616551574839497728,1517713077111390347,6⟩,38960524515611648)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨40,616551574839497728,1229483800471306379,6⟩,616544977769731072)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨24,616551574839497728,1229482700976455819,6⟩,616551574772388864)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨45,1048791585967571968,1157477883479883915,6⟩,1048789249505362944)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨46,1048791585967571968,1157513067851972747,6⟩,1048786913043153920)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨40,1048791585967571968,1157443798619422859,6⟩,1048784988897805312)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨12,1048791585967571968,1157442699107799179,6⟩,1048791585967571968)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨45,5732606254371836928,4538992845422731,6⟩,5732604055348581376)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F248
