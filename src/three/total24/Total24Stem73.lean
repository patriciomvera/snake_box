import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root292 : State × Nat := (⟨49,8174446139046892544,579275504352264331,6⟩,8165157464815440896)
def list292 : List Nat := []
theorem cover292 : (collect 15 root292.1 root292.2).all list292.contains = true := by
  decide +kernel
#print axioms cover292
def root293 : State × Nat := (⟨55,8174446139046892544,614741351417806987,6⟩,8147424541282669568)
def list293 : List Nat := [3001988164573496459]
theorem cover293 : (collect 15 root293.1 root293.2).all list293.contains = true := by
  decide +kernel
#print axioms cover293
def root294 : State × Nat := (⟨42,8212157188856353792,576473948724691083,6⟩,8212085703420678144)
def list294 : List Nat := [7575965332214677643]
theorem cover294 : (collect 15 root294.1 root294.2).all list294.contains = true := by
  decide +kernel
#print axioms cover294
def root295 : State × Nat := (⟨41,8212157188856353792,576471749701435531,6⟩,8212120904972637184)
def list295 : List Nat := [5306730682890096779, 6423375948572558475, 6423375948572561547, 7576544895084826763]
theorem cover295 : (collect 15 root295.1 root295.2).all list295.contains = true := by
  decide +kernel
#print axioms cover295
end C24
