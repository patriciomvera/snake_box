import C7FastCore
namespace SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem endRow : rowOK 232 = true := rfl
theorem checked58 : ∀ j : Fin 1, rowOK (232+j.val) = true := by
  intro j
  have zero : j.val = 0 := by have h := j.isLt; omega
  simpa only [zero,Nat.add_zero] using endRow
#print axioms checked58
end SevenCover
