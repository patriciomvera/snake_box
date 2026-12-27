import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root284 : State × Nat := (⟨62,3527289875507450880,5476377149164257419,6⟩,2356283603646944256)
def list284 : List Nat := []
theorem cover284 : (collect 15 root284.1 root284.2).all list284.contains = true := by
  decide +kernel
#print axioms cover284
def root285 : State × Nat := (⟨50,3527289875507450880,865817030643712139,6⟩,3508993984841126912)
def list285 : List Nat := []
theorem cover285 : (collect 15 root285.1 root285.2).all list285.contains = true := by
  decide +kernel
#print axioms cover285
def root286 : State × Nat := (⟨42,3527289875507450880,864695528783380619,6⟩,3527218390071775232)
def list286 : List Nat := []
theorem cover286 : (collect 15 root286.1 root286.2).all list286.contains = true := by
  decide +kernel
#print axioms cover286
def root287 : State × Nat := (⟨56,5833698033697821696,792633536698941579,6⟩,4680493954585859072)
def list287 : List Nat := []
theorem cover287 : (collect 15 root287.1 root287.2).all list287.contains = true := by
  decide +kernel
#print axioms cover287
end C24
