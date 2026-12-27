import F292Start
namespace C24Bank.F292
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,6917660299313288192,602074977465827467,6⟩,2305974006003799040)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨60,6917660299313288192,1736982083563192459,6⟩,113679217726464)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨36,6917660299313288192,584060647675822219,6⟩,6917642294810383360)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨20,6917660299313288192,584060578957394059,6⟩,6917660299038561280)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨60,6935673667014890496,1804536077973749899,6⟩,18127046919328768)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨40,6935673667014890496,651615672878530699,6⟩,6935649477759079424)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨24,6935673667014890496,651614573383680139,6⟩,6935673666746455040)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨54,4683874746696471552,610800701743857803,6⟩,72188453386982400)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨60,4683874746696471552,1745707807841222795,6⟩,113541776675840)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨36,4683874746696471552,592786371953852555,6⟩,4683856879632520192)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F292
