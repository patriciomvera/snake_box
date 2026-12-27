import F013Start
namespace C24Bank.F013
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨43,55597031013744640,4179349250561298635,6⟩,55451895478878208)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨27,55597031013744640,4179340454602494155,6⟩,55597028799152128)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨48,343554728415985664,3603724127094984907,6⟩,342428828509143040)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨51,343554728415985664,3605694451931959499,6⟩,306400031490179072)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨40,346078107601731584,3602883000699736267,6⟩,346073709555220480)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨43,346078107601731584,3602890697281130699,6⟩,345932972066865152)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨27,346088003072163840,3602879702332625099,6⟩,346088000857571328)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨54,866255821783433216,3521814908872184011,6⟩,865129921876590592)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨51,866255821783433216,3506052310176387275,6⟩,288669169573167104)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨48,883988745316204544,3468616138273870027,6⟩,882862845409361920)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F013
