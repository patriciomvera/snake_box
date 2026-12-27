import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root336 : State × Nat := (⟨42,1258599364296971264,9799845985445249163,6⟩,1258527878861295616)
def list336 : List Nat := [11052691588194276491]
theorem cover336 : (collect 15 root336.1 root336.2).all list336.contains = true := by
  decide +kernel
#print axioms cover336
def root337 : State × Nat := (⟨41,1258599364296971264,9799843786421993611,6⟩,1258563080413254656)
def list337 : List Nat := [9810840363113415819, 9810874447973876875, 9810910663138116747, 9810910800809854091, 9810944747998577803, 9881754602713683083, 9881824954277991563, 9882387904229315723, 9899820471861417099, 11034780492205687947, 11034957582328693899, 11052724521969947787, 11052794873534256267, 11052971963658306699]
theorem cover337 : (collect 15 root337.1 root337.2).all list337.contains = true := by
  decide +kernel
#print axioms cover337
def root338 : State × Nat := (⟨52,1658308949506790400,9281918834158108811,6⟩,505105901202707456)
def list338 : List Nat := []
theorem cover338 : (collect 15 root338.1 root338.2).all list338.contains = true := by
  decide +kernel
#print axioms cover338
def root339 : State × Nat := (⟨50,1658308949506790400,9278541134437580939,6⟩,1369797081198236672)
def list339 : List Nat := []
theorem cover339 : (collect 15 root339.1 root339.2).all list339.contains = true := by
  decide +kernel
#print axioms cover339
end C24
