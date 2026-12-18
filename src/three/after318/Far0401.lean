import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p401_0 : List Key := [(5272672208491426955, 0, 10, 56), (5272672208491426955, 0, 56, 10)]
theorem checked401_0 : p401_0.all (fun (_,x,y,z) => !possible 5272672208491426955 x y z) = true := by decide +kernel
def p401_1 : List Key := [(5272672208491426955, 10, 0, 62), (5272672208491426955, 10, 62, 0)]
theorem checked401_1 : p401_1.all (fun (_,x,y,z) => !possible 5272672208491426955 x y z) = true := by decide +kernel
def p401_2 : List Key := [(5272672208491426955, 56, 0, 62), (5272672208491426955, 56, 62, 0), (5272672208491426955, 62, 10, 56)]
theorem checked401_2 : p401_2.all (fun (_,x,y,z) => !possible 5272672208491426955 x y z) = true := by decide +kernel
def p401_3 : List Key := [(5272672208491426955, 62, 56, 10)]
theorem checked401_3 : p401_3.all (fun (_,x,y,z) => !possible 5272672208491426955 x y z) = true := by decide +kernel
theorem pass401 : accepted 5272672208491426955 4620764067734270091 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5272672208491426955 4620764067734270091 = p401_0 ++ p401_1 ++ p401_2 ++ p401_3 from by decide +kernel]
  simp only [List.all_append,checked401_0,checked401_1,checked401_2,checked401_3,Bool.and_self]
theorem donor401 {s x y z : Nat} (mark : Marked 24 s 5272672208491426955 x y z) :
    LightExcluded s 24 5272672208491426955 x y z := applyCheck pass401 mark
#print axioms donor401
end C24Far
