import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p175_0 : List Key := [(696100210590659723, 0, 34, 48)]
theorem checked175_0 : p175_0.all (fun (_,x,y,z) => !possible 696100210590659723 x y z) = true := by decide +kernel
def p175_1 : List Key := [(696100210590659723, 0, 48, 34)]
theorem checked175_1 : p175_1.all (fun (_,x,y,z) => !possible 696100210590659723 x y z) = true := by decide +kernel
def p175_2 : List Key := [(696100210590659723, 10, 34, 48)]
theorem checked175_2 : p175_2.all (fun (_,x,y,z) => !possible 696100210590659723 x y z) = true := by decide +kernel
def p175_3 : List Key := [(696100210590659723, 10, 48, 34)]
theorem checked175_3 : p175_3.all (fun (_,x,y,z) => !possible 696100210590659723 x y z) = true := by decide +kernel
def p175_4 : List Key := [(696100210590659723, 34, 0, 10)]
theorem checked175_4 : p175_4.all (fun (_,x,y,z) => !possible 696100210590659723 x y z) = true := by decide +kernel
def p175_5 : List Key := [(696100210590659723, 34, 10, 0)]
theorem checked175_5 : p175_5.all (fun (_,x,y,z) => !possible 696100210590659723 x y z) = true := by decide +kernel
def p175_6 : List Key := [(696100210590659723, 48, 0, 10)]
theorem checked175_6 : p175_6.all (fun (_,x,y,z) => !possible 696100210590659723 x y z) = true := by decide +kernel
def p175_7 : List Key := [(696100210590659723, 48, 10, 0)]
theorem checked175_7 : p175_7.all (fun (_,x,y,z) => !possible 696100210590659723 x y z) = true := by decide +kernel
theorem pass175 : accepted 696100210590659723 341095563 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 696100210590659723 341095563 = p175_0 ++ p175_1 ++ p175_2 ++ p175_3 ++ p175_4 ++ p175_5 ++ p175_6 ++ p175_7 from by decide +kernel]
  simp only [List.all_append,checked175_0,checked175_1,checked175_2,checked175_3,checked175_4,checked175_5,checked175_6,checked175_7,Bool.and_self]
theorem donor175 {s x y z : Nat} (mark : Marked 24 s 696100210590659723 x y z) :
    LightExcluded s 24 696100210590659723 x y z := applyCheck pass175 mark
#print axioms donor175
end C24Far
