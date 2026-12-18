import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p1_0 : List Key := [(9917834937763153035, 0, 34, 56)]
theorem checked1_0 : p1_0.all (fun (_,x,y,z) => !possible 9917834937763153035 x y z) = true := by decide +kernel
def p1_1 : List Key := [(9917834937763153035, 0, 56, 34)]
theorem checked1_1 : p1_1.all (fun (_,x,y,z) => !possible 9917834937763153035 x y z) = true := by decide +kernel
def p1_2 : List Key := [(9917834937763153035, 25, 34, 56), (9917834937763153035, 25, 56, 34)]
theorem checked1_2 : p1_2.all (fun (_,x,y,z) => !possible 9917834937763153035 x y z) = true := by decide +kernel
def p1_3 : List Key := [(9917834937763153035, 34, 0, 25), (9917834937763153035, 34, 25, 0)]
theorem checked1_3 : p1_3.all (fun (_,x,y,z) => !possible 9917834937763153035 x y z) = true := by decide +kernel
def p1_4 : List Key := [(9917834937763153035, 56, 0, 25)]
theorem checked1_4 : p1_4.all (fun (_,x,y,z) => !possible 9917834937763153035 x y z) = true := by decide +kernel
def p1_5 : List Key := [(9917834937763153035, 56, 25, 0)]
theorem checked1_5 : p1_5.all (fun (_,x,y,z) => !possible 9917834937763153035 x y z) = true := by decide +kernel
theorem pass1 : accepted 9917834937763153035 911525003 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 9917834937763153035 911525003 = p1_0 ++ p1_1 ++ p1_2 ++ p1_3 ++ p1_4 ++ p1_5 from by decide +kernel]
  simp only [List.all_append,checked1_0,checked1_1,checked1_2,checked1_3,checked1_4,checked1_5,Bool.and_self]
theorem donor1 {s x y z : Nat} (mark : Marked 26 s 9917834937763153035 x y z) :
    LightExcluded 0 22 9917834937763153035 x y z := applyCheck pass1 mark
#print axioms donor1
end Q7Extend
