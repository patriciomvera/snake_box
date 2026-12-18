import F310Start
namespace C24Bank.F310
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨45,220407001785832448,13835164091582283915,6⟩,220404802762576896)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨53,220407001785832448,13844136106464936075,6⟩,219844051830313984)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨53,220160711180162048,13848639568653353099,6⟩,219597761224643584)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨48,220160711180162048,13839913844375322763,6⟩,146414267281970176)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨20,220160711180162048,13839632369399660683,6⟩,220160710905435136)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨51,230293947781485568,13838506417952161931,6⟩,229730997828064256)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨48,230293947781485568,13836536093115187339,6⟩,153169804162765824)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨18,230293947781485568,13836254618138738827,6⟩,230293947710182400)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
end C24Bank.F310
