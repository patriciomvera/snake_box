import F271Start
namespace C24Bank.F271
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨46,3684576852085575680,19210944387514507,6⟩,3684554861853020160)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨36,8336790869112786944,1126263033200779,6⟩,8332269539860418560)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨46,8336790869112786944,1196563057901707,6⟩,3725087258499354624)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨43,8336781042227613696,1139113575350411,6⟩,8336778843204358144)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨40,8336781042227613696,1131416993955979,6⟩,8264703656980385792)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨46,8336781042227613696,1200686226505867,6⟩,3725077431614181376)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
end C24Bank.F271
