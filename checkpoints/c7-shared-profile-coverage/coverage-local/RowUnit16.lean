import C7FastCore
namespace SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked16 : ∀ j : Fin 4, rowOK (64+j.val) = true := by decide +kernel
#print axioms checked16
end SevenCover
