import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root152 : State × Nat := (⟨52,10299538232695849984,1157425104502698123,6⟩,10272235091235439616)
def list152 : List Nat := [10564397235333017739, 10564404931914412171]
theorem cover152 : (collect 15 root152.1 root152.2).all list152.contains = true := by
  decide +kernel
#print axioms cover152
def root153 : State × Nat := (⟨26,10376117018440238080,1946198155,5⟩,10087886642154045440)
def list153 : List Nat := []
theorem cover153 : (collect 15 root153.1 root153.2).all list153.contains = true := by
  decide +kernel
#print axioms cover153
def root154 : State × Nat := (⟨22,10376117018440238080,1883283595,5⟩,10358102619930493952)
def list154 : List Nat := [9486074435086885003, 9486091752395022475, 9918416700645352587]
theorem cover154 : (collect 15 root154.1 root154.2).all list154.contains = true := by
  decide +kernel
#print axioms cover154
def root155 : State × Nat := (⟨62,10376117018440238080,4611686020306477195,6⟩,846429838180090880)
def list155 : List Nat := []
theorem cover155 : (collect 15 root155.1 root155.2).all list155.contains = true := by
  decide +kernel
#print axioms cover155
end C24
