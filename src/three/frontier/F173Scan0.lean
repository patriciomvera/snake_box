import F173Start
namespace C24Bank.F173
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨51,1081531470037910528,60798595509559435,6⟩,504507767781065728)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨63,1081531470037910528,9281918832550649995,6⟩,505070717734487040)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,10016673113560843264,25895698397438091,6⟩,9439649411303998464)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨58,10016673113560843264,311874274735464587,6⟩,9368150369105871872)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨34,10016673113560843264,23643915763622027,6⟩,10016668715514332160)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨18,10016673113560843264,23643898584014987,6⟩,10016673113493734400)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨63,795482523881964544,13857576053959073931,6⟩,219021771578541056)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨58,795482523881964544,4922434393256009867,6⟩,146959779426993152)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨46,795482523881964544,4634274385848475787,6⟩,795460533649409024)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨30,795482523881964544,4634204018178039947,6⟩,795482523814855680)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F173
