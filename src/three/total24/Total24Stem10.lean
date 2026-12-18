import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root040 : State × Nat := (⟨13,10376222296678596608,1879072971,5⟩,10376187112306507776)
def list040 : List Nat := []
theorem cover040 : (collect 15 root040.1 root040.2).all list040.contains = true := by
  decide +kernel
#print axioms cover040
def root041 : State × Nat := (⟨61,10376222296678596608,2305843011092758731,6⟩,999692688121135104)
def list041 : List Nat := []
theorem cover041 : (collect 15 root041.1 root041.2).all list041.contains = true := by
  decide +kernel
#print axioms cover041
def root042 : State × Nat := (⟨25,12610007711856467968,1392525515,5⟩,12465892523646394368)
def list042 : List Nat := []
theorem cover042 : (collect 15 root042.1 root042.2).all list042.contains = true := by
  decide +kernel
#print axioms cover042
def root043 : State × Nat := (⟨56,12610007711856467968,72057595396899019,6⟩,12177379573140561920)
def list043 : List Nat := []
theorem cover043 : (collect 15 root043.1 root043.2).all list043.contains = true := by
  decide +kernel
#print axioms cover043
end C24
