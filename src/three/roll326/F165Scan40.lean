import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v40 : State × Nat := (⟨46,14483022678339093504,72146655067021451,6⟩,9871336385033798656)
theorem scan40 : (Fast.scan 12 v40.1 v40.2).all values.contains = true := by decide +kernel
def v41 : State × Nat := (⟨36,14483022678339093504,72076355042320523,6⟩,14478518666394862592)
theorem scan41 : (Fast.scan 12 v41.1 v41.2).all values.contains = true := by decide +kernel
end C24Bank.F165
