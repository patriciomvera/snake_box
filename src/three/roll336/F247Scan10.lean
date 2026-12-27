import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨58,1946257833196524544,307370677259763851,6⟩,1297735088741553152)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨34,1946257833196524544,19140318287921291,6⟩,1946253435150013440)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨60,795799251815764992,5782621924235444363,6⟩,723724065591792640)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨58,795799251815764992,4917930795780309131,6⟩,147276507360793600)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨46,795799251815764992,4629770788372775051,6⟩,795777261583209472)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨36,2236951046674977792,18014744798593163,6⟩,2236933317049979904)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨34,2236951046674977792,18014693258985611,6⟩,2236946648628466688)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨46,2236951046674977792,18085044823294091,6⟩,2236929056442422272)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
end C24Bank.F247
