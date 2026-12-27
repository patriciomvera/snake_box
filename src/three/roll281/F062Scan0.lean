import F062Start
namespace C24Bank.F062
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨40,233910121597763584,13835252669914038475,6⟩,161848129513324544)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨36,233910121597763584,13835251639121887435,6⟩,229406521970393088)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨40,89795002241384448,13835237276751249611,6⟩,17733010156945408)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨57,89795002241384448,13979351365315477707,6⟩,17174458216480768)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨36,224904021854650368,13835234184374796491,6⟩,220400422227279872)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,224904021854650368,13844241314910060747,6⟩,219837472271761408)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨29,233911289291997184,13835233978753245387,6⟩,233911289256345600)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨40,233923504715866112,13835213087495438539,6⟩,161848318491893760)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨34,233923504715866112,13835212005163679947,6⟩,232797604809023488)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨40,89808333819879424,13835210888472182987,6⟩,17733147595907072)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F062
