import F033Start
namespace C24Bank.F033
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨60,2374155889989132288,2089670230455369931,6⟩,63791688962023424)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨48,2374155889989132288,937030200825233611,6⟩,2369089340408340480)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨40,2374155889989132288,936749825360150731,6⟩,2374136098779832320)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨24,2374155889989132288,936748725865300171,6⟩,2374155889989132288)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨48,3509064078434770944,866098506694148299,6⟩,3503997528853979136)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨54,3509064078434770944,883831430226919627,6⟩,3468531681788436480)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨34,3509064078434770944,865817048897306827,6⟩,3509064078434770944)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨18,3509064078434770944,865817031717699787,6⟩,3509064078434770944)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨40,3527358852409597952,864696629368733899,6⟩,3527339061200297984)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨34,3527358852409597952,864695547036975307,6⟩,3527358852409597952)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F033
