import F176Start
namespace C24Bank.F176
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨34,15060141952425001984,12947866647568523,6⟩,15060137279500583936)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨18,15060141952425001984,12947849467961483,6⟩,15060141952353698816)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨58,5854775535032599552,876513078015991947,6⟩,1171027524453663744)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨63,5854775535032599552,9811654738719056011,6⟩,1243089516605211648)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨43,5854775535032599552,588291497957302411,6⟩,5854768937962832896)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨27,5854775535032599552,588282701998497931,6⟩,5854775534965490688)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨58,13854299870825022464,513973308012667019,6⟩,9241483554377171968)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨60,13854299870825022464,1378664436467802251,6⟩,9242596260211590144)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨40,13854299870825022464,225744031372583051,6⟩,13854277880592466944)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨24,13854299870825022464,225742931877732491,6⟩,13854299870757913600)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F176
