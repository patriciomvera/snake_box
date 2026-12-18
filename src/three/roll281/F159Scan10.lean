import F159Start
namespace C24Bank.F159
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨63,795482523865187328,13857576054225412235,6⟩,219021771561763840)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨58,795482523865187328,4922434393522348171,6⟩,146959779410215936)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨46,795482523865187328,4634274386114814091,6⟩,795460533632631808)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨34,10307084919691805696,22518291001024651,6⟩,10307080521645294592)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨46,10307084919691805696,22588642565333131,6⟩,10307062929459250176)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,14735882864059220992,7599825177583755,6⟩,14123393314736833536)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨57,14735882864059220992,149463213439754379,6⟩,14159419912732541952)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨51,14591767658803233792,8162775131005067,6⟩,13979278109480846336)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨58,14591767658803233792,294141351469031563,6⟩,9403616489958802432)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨34,14591767658803233792,5910992497189003,6⟩,14591762985878815744)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F159
