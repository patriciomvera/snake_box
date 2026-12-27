import F148Start
namespace C24Bank.F148
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨51,5693762982614664192,51791395984289931,6⟩,5116176330404398080)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨63,5693762982614664192,9272911633025380491,6⟩,505616211883852800)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,14773019831393584128,16325548918747275,6⟩,14195433179183318016)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨57,14773019831393584128,158188937180917899,6⟩,14124499285995422720)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨63,5551899594352493568,11542725845220110475,6⟩,363752823621682176)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨57,5551899594352493568,2463468996441190539,6⟩,4903379048954332160)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨51,3387356886008595456,60798595239030923,6⟩,2810333183751750656)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨63,3387356886008595456,9281918832280121483,6⟩,505053124491478016)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨51,12322498529531528192,25895698126909579,6⟩,11745474827274683392)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨58,12322498529531528192,311874274464936075,6⟩,11673975785076556800)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F148
