import F010Start
namespace C24Bank.F010
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨18,11579504717341917184,361413870381977803,6⟩,11579504717341917184)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨43,11599762119572324352,360301164614406347,6⟩,11599619183060713472)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨34,11599762119572324352,360292385701253323,6⟩,11599762119572324352)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,16771596552973320192,75153819066978507,6⟩,16159107003650932736)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨53,16771596552973320192,81909218508034251,6⟩,14429724609299611648)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨51,16762589336538447872,75716769020399819,6⟩,16150099787216060416)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨54,16762589336538447872,91479367716196555,6⟩,12114874521092096000)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨34,16762589336538447872,73464986386583755,6⟩,16762584938491936768)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨18,16762589336538447872,73464969206976715,6⟩,16762589336538447872)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨53,16755833885558046720,85849868181983435,6⟩,14413961941884338176)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F010
