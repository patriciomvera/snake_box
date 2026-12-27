import C7FastCore
namespace SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked19 : ∀ j : Fin 4, rowOK (76+j.val) = true := by decide +kernel
#print axioms checked19
end SevenCover
