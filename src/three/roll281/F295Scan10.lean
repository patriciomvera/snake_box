import F295Start
namespace C24Bank.F295
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨12,4753268224063439872,576524526259572875,6⟩,4753268223795004416)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨36,5897252898159727616,576507140231954571,6⟩,5892749023654450176)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨53,5897252898159727616,585514270767218827,6⟩,5856157551557874688)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨60,4744331462272357376,4035271447894065291,6⟩,56084249911235584)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨53,4744331462272357376,2891357142541959307,6⟩,4703236115670504448)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
end C24Bank.F295
