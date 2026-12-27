import F029Start
namespace C24Bank.F029
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,1121043518618599424,22518001898111179,6⟩,1083888821692792832)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨48,1121043518618599424,4785078365339851,6⟩,1047297074720407552)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨60,1121043518618599424,1157425107995476171,6⟩,1048968332394627072)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨36,1121043518618599424,4503672108105931,6⟩,1121025788993601536)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨54,1084451634207260672,31525201151803595,6⟩,1083325734300418048)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨48,1084451634207260672,13792277619032267,6⟩,1011268140262490112)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨60,1084451634207260672,1166432307249168587,6⟩,1012376447983288320)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨36,1084451634207260672,13510871361798347,6⟩,1084434042021216256)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨54,2235402882696609792,63050398543397067,6⟩,2234276982789767168)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨51,2235402882696609792,47287799847600331,6⟩,1657816230486343680)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F029
