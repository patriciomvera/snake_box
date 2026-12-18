import F028Start
namespace C24Bank.F028
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨58,648164526936817664,360287973998084299,6⟩,70573476680040448)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨60,648164526936817664,1224979102453219531,6⟩,643643335123402752)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨48,648164526936817664,72339072823083211,6⟩,641972077449183232)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨40,648164526936817664,72058697358000331,6⟩,648140337681006592)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨58,71138625656717312,504403162057162955,6⟩,70008327703363584)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨60,71138625656717312,1369094290512298187,6⟩,66617433843302400)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨48,71138625656717312,216454260882161867,6⟩,65509126122504192)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨40,71138625656717312,216173885417078987,6⟩,71116635424161792)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨58,1222082108845195264,1008806320322658507,6⟩,1220951810891841536)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨51,1222082108845195264,722827743984632011,6⟩,1184927411919388672)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F028
