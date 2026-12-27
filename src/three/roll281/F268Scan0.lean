import F268Start
namespace C24Bank.F268
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,7120049672088977408,9007201891942539,6⟩,4777614778463944704)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨54,7111042472834236416,18014401148780683,6⟩,2462201482603134976)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨53,7101753729883308032,13510801517215883,6⟩,4759318836258275328)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨54,7101753729883308032,22518000771956875,6⟩,2452912739652206592)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨48,7101753729883308032,4785077239185547,6⟩,7100064880023044096)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨36,7101753729883308032,4503670981951627,6⟩,7101735725380403200)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨45,7133436157443964928,52779192193163,6⟩,4827590811768061952)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨46,7133436157443964928,87963564281995,6⟩,2521745466092158976)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨40,7133436157443964928,18694331732107,6⟩,7133429560374198272)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨36,7133436157443964928,17663539581067,6⟩,7128932145499734016)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F268
