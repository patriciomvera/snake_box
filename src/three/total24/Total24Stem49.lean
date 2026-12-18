import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root196 : State × Nat := (⟨52,3454119575443211264,4503603118112907,6⟩,3426816433982800896)
def list196 : List Nat := []
theorem cover196 : (collect 15 root196.1 root196.2).all list196.contains = true := by
  decide +kernel
#print axioms cover196
def root197 : State × Nat := (⟨44,3458605582886634496,17595675742347,6⟩,3458498861539263488)
def list197 : List Nat := []
theorem cover197 : (collect 15 root197.1 root197.2).all list197.contains = true := by
  decide +kernel
#print axioms cover197
def root198 : State × Nat := (⟨61,1076201380007642112,3458764517310234763,6⟩,923043808304956416)
def list198 : List Nat := []
theorem cover198 : (collect 15 root198.1 root198.2).all list198.contains = true := by
  decide +kernel
#print axioms cover198
def root199 : State × Nat := (⟨56,1076201380007642112,1224979102134468747,6⟩,643573241291736064)
def list199 : List Nat := []
theorem cover199 : (collect 15 root199.1 root199.2).all list199.contains = true := by
  decide +kernel
#print axioms cover199
end C24
