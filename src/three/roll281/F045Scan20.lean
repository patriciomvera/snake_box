import F045Start
namespace C24Bank.F045
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨57,12144165457200685056,220957858061107403,6⟩,9261859496626757632)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨58,12144165457200685056,365073046136963275,6⟩,11567700306850750464)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨40,12144165457200685056,76843769496879307,6⟩,12144141267944873984)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨45,12650205650840985600,4538991501131979,6⟩,10344219705115672576)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨45,12650204551329357824,4556446248222923,6⟩,10344218605604044800)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨40,12650204551329357824,4522361387761867,6⟩,12578140360221663232)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
end C24Bank.F045
