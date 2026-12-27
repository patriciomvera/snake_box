import C7FastCore
namespace SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked53 : ∀ j : Fin 4, rowOK (212+j.val) = true := by decide +kernel
#print axioms checked53
end SevenCover
