import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root132 : State × Nat := (⟨59,2502659388061515776,5476377147956314251,6⟩,2356283603944734720)
def list132 : List Nat := []
theorem cover132 : (collect 15 root132.1 root132.2).all list132.contains = true := by
  decide +kernel
#print axioms cover132
def root133 : State × Nat := (⟨56,2502659388061515776,4971973989690818699,6⟩,2358261625480544256)
def list133 : List Nat := []
theorem cover133 : (collect 15 root133.1 root133.2).all list133.contains = true := by
  decide +kernel
#print axioms cover133
def root134 : State × Nat := (⟨50,2502659388061515776,4901042295559733387,6⟩,2500126096090988544)
def list134 : List Nat := []
theorem cover134 : (collect 15 root134.1 root134.2).all list134.contains = true := by
  decide +kernel
#print axioms cover134
def root135 : State × Nat := (⟨42,2502659388061515776,4899920793699401867,6⟩,2502649475276996608)
def list135 : List Nat := []
theorem cover135 : (collect 15 root135.1 root135.2).all list135.contains = true := by
  decide +kernel
#print axioms cover135
end C24
