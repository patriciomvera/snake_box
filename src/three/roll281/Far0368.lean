import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p368_0 : List Key := [(5199207239672705163, 0, 25, 40), (5199207239672705163, 0, 40, 25), (5199207239672705163, 25, 0, 62)]
theorem checked368_0 : p368_0.all (fun (_,x,y,z) => !possible 5199207239672705163 x y z) = true := by decide +kernel
def p368_1 : List Key := [(5199207239672705163, 25, 62, 0), (5199207239672705163, 40, 0, 62), (5199207239672705163, 40, 62, 0)]
theorem checked368_1 : p368_1.all (fun (_,x,y,z) => !possible 5199207239672705163 x y z) = true := by decide +kernel
def p368_2 : List Key := [(5199207239672705163, 62, 25, 40), (5199207239672705163, 62, 40, 25)]
theorem checked368_2 : p368_2.all (fun (_,x,y,z) => !possible 5199207239672705163 x y z) = true := by decide +kernel
theorem pass368 : accepted 5199207239672705163 4622734392573603979 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5199207239672705163 4622734392573603979 = p368_0 ++ p368_1 ++ p368_2 from by decide +kernel]
  simp only [List.all_append,checked368_0,checked368_1,checked368_2,Bool.and_self]
theorem donor368 {s x y z : Nat} (mark : Marked 24 s 5199207239672705163 x y z) :
    LightExcluded s 24 5199207239672705163 x y z := applyCheck pass368 mark
#print axioms donor368
end C24Far
