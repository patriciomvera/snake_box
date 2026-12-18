import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p325_0 : List Key := [(4711660643231781003, 0, 56, 62), (4711660643231781003, 0, 62, 56)]
theorem checked325_0 : p325_0.all (fun (_,x,y,z) => !possible 4711660643231781003 x y z) = true := by decide +kernel
def p325_1 : List Key := [(4711660643231781003, 18, 56, 62), (4711660643231781003, 18, 62, 56)]
theorem checked325_1 : p325_1.all (fun (_,x,y,z) => !possible 4711660643231781003 x y z) = true := by decide +kernel
def p325_2 : List Key := [(4711660643231781003, 56, 0, 18), (4711660643231781003, 56, 18, 0)]
theorem checked325_2 : p325_2.all (fun (_,x,y,z) => !possible 4711660643231781003 x y z) = true := by decide +kernel
def p325_3 : List Key := [(4711660643231781003, 62, 0, 18), (4711660643231781003, 62, 18, 0)]
theorem checked325_3 : p325_3.all (fun (_,x,y,z) => !possible 4711660643231781003 x y z) = true := by decide +kernel
theorem pass325 : accepted 4711660643231781003 1040502923 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4711660643231781003 1040502923 = p325_0 ++ p325_1 ++ p325_2 ++ p325_3 from by decide +kernel]
  simp only [List.all_append,checked325_0,checked325_1,checked325_2,checked325_3,Bool.and_self]
theorem donor325 {s x y z : Nat} (mark : Marked 24 s 4711660643231781003 x y z) :
    LightExcluded s 24 4711660643231781003 x y z := applyCheck pass325 mark
#print axioms donor325
end C24Far
