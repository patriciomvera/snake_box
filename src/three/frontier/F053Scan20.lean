import F053Start
namespace C24Bank.F053
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨36,9866980119425327104,1224996760707940555,6⟩,9866979981986373632)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,12159928124987940864,75153819939389643,6⟩,11547438575665553408)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨53,12159928124987940864,81909219380445387,6⟩,9818056181314232320)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,12150920908553330688,75716769892810955,6⟩,11538431359230943232)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨54,12150920908553330688,91479368588607691,6⟩,12114892111534366720)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨34,12150920908553330688,73464987258994891,6⟩,12150916510506819584)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨53,12144165457571618816,85849869054394571,6⟩,9802293513897910272)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨54,12144165457571618816,94857068309135563,6⟩,12108136660552654848)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨36,12144165457571618816,76842738519130315,6⟩,12144147727946620928)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨20,12144165457571618816,76842669800702155,6⟩,12144165457569521664)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F053
