import C7FastCore
namespace SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked23 : ∀ j : Fin 4, rowOK (92+j.val) = true := by decide +kernel
#print axioms checked23
end SevenCover
