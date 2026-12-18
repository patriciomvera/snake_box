import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨54,9839888428333007872,1247497097368871051,6⟩,9802733456525100032)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨36,9839888428333007872,1229482767578865803,6⟩,9839888016016147456)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨20,9839888428333007872,1229482698860437643,6⟩,9839888428328813568)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨46,9866839657354101760,1225067060162240651,6⟩,9866834984429683712)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨36,9866839657354101760,1224996760137539723,6⟩,9866839245037241344)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨51,14465665856502498304,75153819368988811,6⟩,13853176307180110848)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨53,14465665856502498304,81909218810044555,6⟩,14429636922044580864)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨51,14456658640067625984,75716769322410123,6⟩,13844169090745238528)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨54,14456658640067625984,91479368018206859,6⟩,9808943549739172864)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨34,14456658640067625984,73464986688594059,6⟩,14456653967143207936)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F165
