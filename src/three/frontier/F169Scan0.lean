import F169Start
namespace C24Bank.F169
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨60,49840260797170688,6773413840135692427,6⟩,45319068983755776)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨54,49840260797170688,5638506734038327435,6⟩,9307589268734976)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨46,49840260797170688,5620562704273023115,6⟩,49822393733219328)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨30,49840260797170688,5620492336602587275,6⟩,49840260792976384)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨48,1202550643065095168,1010213691985010827,6⟩,1198047043437724672)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨54,1202550643065095168,1027946615517782155,6⟩,1162017971536659456)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨34,1202550643065095168,1009932234188169355,6⟩,1202550368187188224)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨18,1202550643065095168,1009932217008562315,6⟩,1202550643060900864)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨40,1220775048295743488,1008811814659596427,6⟩,1220757456109699072)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨46,1220775048295743488,1008881083892146315,6⟩,1220757181231792128)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F169
