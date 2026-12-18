import F159Start
namespace C24Bank.F159
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨51,5693780574767154176,51791396521156747,6⟩,5116193922556888064)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨63,5693780574767154176,9272911633562247307,6⟩,505633804036342784)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,14773037423546074112,16325549455614091,6⟩,14195450771335808000)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨57,14773037423546074112,158188937717784715,6⟩,14124516878181467136)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨51,1081531468947391488,60798595775897739,6⟩,504507766690546688)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨63,1081531468947391488,9281918832816988299,6⟩,505070716643968000)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨51,10016673112470324224,25895698663776395,6⟩,9439649410213479424)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨58,10016673112470324224,311874275001802891,6⟩,9368150368015352832)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨34,10016673112470324224,23643916029960331,6⟩,10016668714423813120)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨18,10016673112470324224,23643898850353291,6⟩,10016673112403215360)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F159
