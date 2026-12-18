import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root104 : State × Nat := (⟨52,12677421243688026112,4503600970645643,6⟩,12650118102227615744)
def list104 : List Nat := []
theorem cover104 : (collect 15 root104.1 root104.2).all list104.contains = true := by
  decide +kernel
#print axioms cover104
def root105 : State × Nat := (⟨61,10299503048252456960,3458764515162767499,6⟩,922973439694995456)
def list105 : List Nat := []
theorem cover105 : (collect 15 root105.1 root105.2).all list105.contains = true := by
  decide +kernel
#print axioms cover105
def root106 : State × Nat := (⟨56,10299503048252456960,1224979099987001483,6⟩,9866874909536550912)
def list106 : List Nat := []
theorem cover106 : (collect 15 root106.1 root106.2).all list106.contains = true := by
  decide +kernel
#print axioms cover106
def root107 : State × Nat := (⟨52,10299503048252456960,1157425105576444043,6⟩,10272199906792046592)
def list107 : List Nat := []
theorem cover107 : (collect 15 root107.1 root107.2).all list107.contains = true := by
  decide +kernel
#print axioms cover107
end C24
