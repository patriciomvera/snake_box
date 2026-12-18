import F249Start
namespace C24Bank.F249
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨58,5332401871749387264,303148552603861131,6⟩,144250702904955904)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨34,5332401871749387264,14918193632018571,6⟩,5332397198824969216)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨18,5332401871749387264,14918176452411531,6⟩,5332401871678084096)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨57,5190537401138942976,229965058659090571,6⟩,4614074449812263936)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨58,5190537401138942976,374080246734946443,6⟩,2386232294511616)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨40,5190537401138942976,85850970094862475,6⟩,5190513211883131904)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨24,5190537401138942976,85849870600011915,6⟩,5190537401071834112)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨58,724005609292436480,6066348700754542731,6⟩,146414558968550400)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨46,724005609292436480,5778188693347008651,6⟩,724000936368018432)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨57,579959690432353280,1382605088289226891,6⟩,3496739105674240)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F249
