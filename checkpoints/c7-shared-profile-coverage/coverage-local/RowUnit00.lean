import C7FastCore
namespace SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked0 : ∀ j : Fin 4, rowOK (0+j.val) = true := by decide +kernel
#print axioms checked0
end SevenCover
