import C7FastCore
namespace SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem directRow36 : rowOK 36 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem directRow37 : rowOK 37 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem directRow38 : rowOK 38 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem directRow39 : rowOK 39 = true := rfl
theorem checked9 : ∀ j : Fin 4, rowOK (36+j.val) = true := by
  intro j
  have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by have h:=j.isLt; omega
  rcases cases with h|h|h|h
  · simpa only [h] using directRow36
  · simpa only [h] using directRow37
  · simpa only [h] using directRow38
  · simpa only [h] using directRow39
#print axioms checked9
end SevenCover
