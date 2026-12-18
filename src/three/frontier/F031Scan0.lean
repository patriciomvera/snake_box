import F031Start
namespace C24Bank.F031
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨58,634600951496572928,3819052487768293579,6⟩,57009901239795712)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨48,634600951496572928,3531103586593292491,6⟩,632912101636308992)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨40,634600951496572928,3530823211128209611,6⟩,634594354426806272)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨24,634600951496572928,3530822111633359051,6⟩,634600951496572928)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨54,904817959946682368,3481282515715506379,6⟩,867663263020875776)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨48,904817959946682368,3463549592182735051,6⟩,903129110086418432)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨36,904817959946682368,3463268185925501131,6⟩,904817822507728896)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨20,904817959946682368,3463268117207072971,6⟩,904817959946682368)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨40,923112733922295808,3458783209276326091,6⟩,923106136852529152)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨36,923112733922295808,3458782178484175051,6⟩,923112596483342336)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F031
