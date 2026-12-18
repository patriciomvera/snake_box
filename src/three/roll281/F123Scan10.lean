import F123Start
namespace C24Bank.F123
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨40,12114751374212726784,91480468020576395,6⟩,12114727184956915712)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨24,12114751374212726784,91479368525725835,6⟩,12114751374179172352)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨57,3468390944869449728,1027946616025301131,6⟩,1161982786645524480)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨63,3468390944869449728,10107203464804221067,6⟩,1162547935655755776)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨43,3468390944869449728,883840224042467467,6⟩,3468388745846194176)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨27,3468390944869449728,883831428083662987,6⟩,3468390944835895296)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨57,11538849173816213504,523543457759805579,6⟩,9232441015592288256)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨60,11538849173816213504,1532349774290796683,6⟩,9232988572416475136)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨40,11538849173816213504,379429369195577483,6⟩,11538829382606913536)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨24,11538849173816213504,379428269700726923,6⟩,11538849173782659072)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F123
