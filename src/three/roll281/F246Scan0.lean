import F246Start
namespace C24Bank.F246
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨46,5835821173250985984,144193256119369867,6⟩,1224134879945691136)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨34,5835821173250985984,144122904555061387,6⟩,5834694998466236416)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨58,5835821173250985984,432353263526903947,6⟩,1223009254849646592)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨10,5835821173250985984,144122887375193227,6⟩,5835821173183877120)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨46,4971129993256240128,144206450258903179,6⟩,359443699950945280)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨36,4971129993256240128,144136150234202251,6⟩,4966625981312009216)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨60,4971129993256240128,1297057586121572491,6⟩,354940375201481728)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨12,4971129993256240128,144136081514729611,6⟩,4971129993256240128)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨46,5835838765437030400,144200952700764299,6⟩,1224134879945691136)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨34,5835838765437030400,144130601136455819,6⟩,5834712590652280832)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F246
