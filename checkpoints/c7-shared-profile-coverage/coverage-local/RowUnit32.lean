import C7FastCore
namespace SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked32 : ∀ j : Fin 4, rowOK (128+j.val) = true := by decide +kernel
#print axioms checked32
end SevenCover
