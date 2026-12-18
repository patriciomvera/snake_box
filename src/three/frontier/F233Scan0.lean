import F233Start
namespace C24Bank.F233
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨51,4680493954314273792,794885337200492683,6⟩,4643339257388467200)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨43,4680493954314273792,792642333479829643,6⟩,4680489556267762688)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,4671495551152555008,218987534850490507,6⟩,4634340854226748416)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨53,4671495551152555008,225742934291546251,6⟩,4630963017067267072)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨43,4682710569755870208,216183780199661707,6⟩,4682706171709359104)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨45,4682710569755870208,216210168478728331,6⟩,4682692840130872320)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨51,68242786910209024,939000525276348555,6⟩,31651039937823744)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨43,68242786910209024,936757521555685515,6⟩,68240587886953472)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨54,52418615563256832,4989988390096109707,6⟩,11885944034821120)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨46,52418615563256832,4972044360330805387,6⟩,52400748499305472)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F233
