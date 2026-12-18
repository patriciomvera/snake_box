import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root300 : State × Nat := (⟨56,160787581430404096,14195346027619319947,6⟩,16389818849432576)
def list300 : List Nat := []
theorem cover300 : (collect 15 root300.1 root300.2).all list300.contains = true := by
  decide +kernel
#print axioms cover300
def root301 : State × Nat := (⟨50,160787581430404096,14124414333488234635,6⟩,158254289459876864)
def list301 : List Nat := []
theorem cover301 : (collect 15 root301.1 root301.2).all list301.contains = true := by
  decide +kernel
#print axioms cover301
def root302 : State × Nat := (⟨42,160787581430404096,14123292831627903115,6⟩,160777668645883904)
def list302 : List Nat := []
theorem cover302 : (collect 15 root302.1 root302.2).all list302.contains = true := by
  decide +kernel
#print axioms cover302
def root303 : State × Nat := (⟨26,160787581430404096,14123288433648500875,6⟩,160787581413363712)
def list303 : List Nat := []
theorem cover303 : (collect 15 root303.1 root303.2).all list303.contains = true := by
  decide +kernel
#print axioms cover303
end C24
