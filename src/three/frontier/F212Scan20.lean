import F212Start
namespace C24Bank.F212
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨43,3653037704421052416,289369473423802507,6⟩,3653035505397796864)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨40,3653037704421052416,289361776842408075,6⟩,3653017913211752448)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨46,3653037704421052416,289431046074957963,6⟩,3653019837357101056)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨10,3653037704421052416,289360677330781323,6⟩,3653037704421052416)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨36,4301565602769671168,1126263909810315,6⟩,4297044273517302784)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨46,4301565602769671168,1196563934511243,6⟩,4301548010583626752)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨43,4301555775884496896,1139114451959947,6⟩,3725092824557817856)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨40,4301555775884496896,1131417870565515,6⟩,4229478390637268992)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨46,4301555775884496896,1200687103115403,6⟩,4301538183698452480)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨10,4301555775884496896,1130318358938763,6⟩,4301555775884496896)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F212
