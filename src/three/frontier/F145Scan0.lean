import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨63,4680441177758237696,10016005571557240971,6⟩,32726362311885824)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,4680441177758237696,794885334516150411,6⟩,4643286480832431104)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨43,4680441177758237696,792642330795487371,6⟩,4680436779711726592)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨27,4680441177758237696,792633534836682891,6⟩,4680441177758237696)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨63,4673694574544421888,11745387828467511435,6⟩,25979759098070016)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,4673694574544421888,2531022990867476619,6⟩,4633162040457036800)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨51,13894814811585512448,218987532166148235,6⟩,13857660114659705856)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨53,13894814811585512448,225742931607203979,6⟩,13854282277498127360)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨43,13906065014560916480,216183777515319435,6⟩,13906060616514405376)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨63,2374033019567866880,10160120759633096843,6⟩,32161213335208960)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F145
