import F184Start
namespace C24Bank.F184
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨48,360955529658631168,11588043316737908875,6⟩,288334985667281920)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨36,360955529658631168,11587761910480674955,6⟩,360937800033633280)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨20,360955529658631168,11587761841762246795,6⟩,360955529658631168)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨48,72725205047313408,11584665617017381003,6⟩,104661055964160)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨58,72725205047313408,11872614518192382091,6⟩,663212895765504)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨34,72725205047313408,11584384159220539531,6⟩,72720807000802304)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨18,72725205047313408,11584384142040932491,6⟩,72725204980204544)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨36,361166618712343552,11583258585731211403,6⟩,361148889087345664)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨34,361166618712343552,11583258534191603851,6⟩,361162220665832448)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨46,361166618712343552,11583328885755912331,6⟩,361144628479788032)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F184
