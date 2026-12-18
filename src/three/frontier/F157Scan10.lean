import F157Start
namespace C24Bank.F157
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨27,68207602538120192,936748723449405579,6⟩,68207602538120192)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨63,52383431325385728,14195346026293928075,6⟩,16354634306421760)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨54,52383431325385728,4989988387948634251,6⟩,11850759796950016)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨46,52383431325385728,4972044358183329931,6⟩,52365564261434368)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨51,9273574019930522624,363665670732292235,6⟩,9236982272958137344)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨54,9273574019930522624,379428269428088971,6⟩,9233041348402086912)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨34,9273574019930522624,361413888098476171,6⟩,9273573745052615680)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨18,9273574019930522624,361413870918869131,6⟩,9273574019926328320)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨43,9293761053416751104,360301165151297675,6⟩,9293758854393495552)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨46,9293761053416751104,360362737802453131,6⟩,9293743186352799744)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F157
