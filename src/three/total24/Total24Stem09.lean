import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root036 : State × Nat := (⟨55,1693141477539192832,9259400837094981835,6⟩,1663868079961284608)
def list036 : List Nat := []
theorem cover036 : (collect 15 root036.1 root036.2).all list036.contains = true := by
  decide +kernel
#print axioms cover036
def root037 : State × Nat := (⟨47,1693141477539192832,9223512777564373195,6⟩,1693097497074081792)
def list037 : List Nat := []
theorem cover037 : (collect 15 root037.1 root037.2).all list037.contains = true := by
  decide +kernel
#print axioms cover037
def root038 : State × Nat := (⟨25,10376222296678596608,1912619211,5⟩,10232107108468523008)
def list038 : List Nat := []
theorem cover038 : (collect 15 root038.1 root038.2).all list038.contains = true := by
  decide +kernel
#print axioms cover038
def root039 : State × Nat := (⟨21,10376222296678596608,1881161931,5⟩,10367215097423855616)
def list039 : List Nat := []
theorem cover039 : (collect 15 root039.1 root039.2).all list039.contains = true := by
  decide +kernel
#print axioms cover039
end C24
