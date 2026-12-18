import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root236 : State × Nat := (⟨44,5764448592135980032,17595138871435,6⟩,5764341870788609024)
def list236 : List Nat := [268305321515324555, 772708479780820107, 808735215215481995, 840260412607075467]
theorem cover236 : (collect 15 root236.1 root236.2).all list236.contains = true := by
  decide +kernel
#print axioms cover236
def root237 : State × Nat := (⟨62,1076201380043293696,5764607525987057803,6⟩,769886236637922304)
def list237 : List Nat := []
theorem cover237 : (collect 15 root237.1 root237.2).all list237.contains = true := by
  decide +kernel
#print axioms cover237
def root238 : State × Nat := (⟨56,1076201380043293696,1224979101597597835,6⟩,643573241327387648)
def list238 : List Nat := []
theorem cover238 : (collect 15 root238.1 root238.2).all list238.contains = true := by
  decide +kernel
#print axioms cover238
def root239 : State × Nat := (⟨52,1076201380043293696,1157425107187040395,6⟩,1048898238582883328)
def list239 : List Nat := []
theorem cover239 : (collect 15 root239.1 root239.2).all list239.contains = true := by
  decide +kernel
#print axioms cover239
end C24
