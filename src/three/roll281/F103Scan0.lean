import F103Start
namespace C24Bank.F103
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,1082340915630309376,63050396128559243,6⟩,1081214740845559808)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,1082340915630309376,47287797432762507,6⟩,504754263420043264)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨63,1082340915630309376,9268408034473853067,6⟩,505880163326885888)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨48,10179330687942000640,9851625530245259,6⟩,10106147193997230080)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨51,10179330687942000640,11821950367219851,6⟩,9601744035731734528)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨57,10179330687942000640,153685338629390475,6⟩,9530810142543839232)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨63,958456741505531904,11538222246668583051,6⟩,381995989202108416)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨57,958456741505531904,2458965397889663115,6⟩,309936196107370496)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨45,958456741505531904,2314885394185896075,6⟩,958436950296231936)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨36,10325943897716686848,9007406758543499,6⟩,10325926030652735488)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F103
