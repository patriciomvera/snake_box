import F337Start
namespace C24Bank.F337
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨46,33495952118776832,9799932846863843467,6⟩,33495677240869888)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨36,33495952118776832,9799862546839142539,6⟩,28991940174545920)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨60,33495952118776832,10952783982726512779,6⟩,28992352222970880)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨12,33495952118776832,9799862478119669899,6⟩,33495951850341376)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨60,33284914588947456,11024823984578396299,6⟩,28781314693141504)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨48,33284914588947456,9872183954948259979,6⟩,27092465101313024)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨24,33284914588947456,9871902479988326539,6⟩,33284914219848704)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨46,105553408717751296,9799966931724304523,6⟩,105553133839844352)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨36,105553408717751296,9799896631699603595,6⟩,101049534212473856)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨60,105553408717751296,10952818067586973835,6⟩,28992214784017408)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F337
