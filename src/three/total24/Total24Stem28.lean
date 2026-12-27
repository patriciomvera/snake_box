import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root112 : State × Nat := (⟨56,13474558378104586240,72057595195605131,6⟩,12177239110933544960)
def list112 : List Nat := [11640413554945867915, 11640431009692958859]
theorem cover112 : (collect 15 root112.1 root112.2).all list112.contains = true := by
  decide +kernel
#print axioms cover112
def root113 : State × Nat := (⟨50,13545490072269225984,1125901048004747,6⟩,13524942381789478912)
def list113 : List Nat := [9483504601231835275]
theorem cover113 : (collect 15 root113.1 root113.2).all list113.contains = true := by
  decide +kernel
#print axioms cover113
def root114 : State × Nat := (⟨59,12896967327881363456,864691129596035211,6⟩,3527219507044024320)
def list114 : List Nat := []
theorem cover114 : (collect 15 root114.1 root114.2).all list114.contains = true := by
  decide +kernel
#print axioms cover114
def root115 : State × Nat := (⟨56,12896967327881363456,360287971330539659,6⟩,11599648060710322176)
def list115 : List Nat := []
theorem cover115 : (collect 15 root115.1 root115.2).all list115.contains = true := by
  decide +kernel
#print axioms cover115
end C24
