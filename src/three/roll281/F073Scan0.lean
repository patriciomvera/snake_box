import F073Start
namespace C24Bank.F073
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,2378110816855531520,4642648266939318475,6⟩,72267670200786944)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,2378110816855531520,4777756255760433355,6⟩,208014547099648)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨57,2387109219883032576,5353654058110435531,6⟩,9206417574600704)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨43,2387109219883032576,5209547666127601867,6⟩,2386961885324910592)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨27,2387109219883032576,5209538870168797387,6⟩,2387109219849478144)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,2882513975121027072,4640677942102343883,6⟩,576670828466282496)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨57,2882513975121027072,4775785930923458763,6⟩,208014547099648)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨57,2891520074847363072,4847280575007965387,6⟩,9214114273435648)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨40,2891520074847363072,4703166486443737291,6⟩,2891495885591552000)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨24,2891520074847363072,4703165386948886731,6⟩,2891520074813808640)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F073
