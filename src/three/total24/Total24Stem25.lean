import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root100 : State × Nat := (⟨61,10376081834068148224,2305843011092791435,6⟩,999552225510686720)
def list100 : List Nat := []
theorem cover100 : (collect 15 root100.1 root100.2).all list100.contains = true := by
  decide +kernel
#print axioms cover100
def root101 : State × Nat := (⟨25,12609867249246011392,1392558219,5⟩,12465752061035937792)
def list101 : List Nat := []
theorem cover101 : (collect 15 root101.1 root101.2).all list101.contains = true := by
  decide +kernel
#print axioms cover101
def root102 : State × Nat := (⟨56,12609867249246011392,72057595396931723,6⟩,12177239110530105344)
def list102 : List Nat := []
theorem cover102 : (collect 15 root102.1 root102.2).all list102.contains = true := by
  decide +kernel
#print axioms cover102
def root103 : State × Nat := (⟨21,12677421243688026112,1345372299,5⟩,12668414044433285120)
def list103 : List Nat := []
theorem cover103 : (collect 15 root103.1 root103.2).all list103.contains = true := by
  decide +kernel
#print axioms cover103
end C24
