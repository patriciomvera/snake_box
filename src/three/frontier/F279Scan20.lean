import F279Start
namespace C24Bank.F279
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨20,66547339982275584,1369094289305403531,6⟩,66547339975984128)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨12,66547339982275584,1369094289304359051,6⟩,66547339982275584)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨51,4656858835455054848,219831959126311051,6⟩,4620830038436090880)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨54,4656858835455054848,235594557822107787,6⟩,9143745126601728)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨34,4656858835455054848,217580176492494987,6⟩,4656854162530636800)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨18,4656858835455054848,217580159312887947,6⟩,4656858835450860544)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨53,4650103384473605120,229965058287894667,6⟩,4614074450013590528)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨54,4650103384473605120,238972257542635659,6⟩,2388294145152000)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨36,4650103384473605120,220957927752630411,6⟩,4650085379970700288)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨20,4650103384473605120,220957859034202251,6⟩,4650103384198878208)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F279
