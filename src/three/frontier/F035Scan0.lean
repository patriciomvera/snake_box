import F035Start
namespace C24Bank.F035
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨60,32143346301673472,11313042267175928011,6⟩,27622154488258560)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨48,32143346301673472,10160402237545791691,6⟩,27076796720881664)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨40,32143346301673472,10160121862080708811,6⟩,32123555092373504)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨24,32143346301673472,10160120762585858251,6⟩,32143346268119040)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨48,1167051534747312128,10089470543414706379,6⟩,1161984985166520320)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨54,1167051534747312128,10107203466947477707,6⟩,1162547935119941632)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨34,1167051534747312128,10089189085617864907,6⟩,1167051534747312128)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨18,1167051534747312128,10089189068438257867,6⟩,1167051534747312128)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨40,1185346308722139136,10088068666089291979,6⟩,1185326517512839168)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨34,1185346308722139136,10088067583757533387,6⟩,1185346308722139136)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F035
