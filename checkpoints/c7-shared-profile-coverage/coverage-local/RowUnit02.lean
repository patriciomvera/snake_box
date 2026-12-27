import C7FastCore
namespace SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked2 : ∀ j : Fin 4, rowOK (8+j.val) = true := by decide +kernel
#print axioms checked2
end SevenCover
