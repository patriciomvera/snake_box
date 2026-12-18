import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p178_0 : List Key := [(696100213275001995, 0, 34, 48)]
theorem checked178_0 : p178_0.all (fun (_,x,y,z) => !possible 696100213275001995 x y z) = true := by decide +kernel
def p178_1 : List Key := [(696100213275001995, 0, 48, 34)]
theorem checked178_1 : p178_1.all (fun (_,x,y,z) => !possible 696100213275001995 x y z) = true := by decide +kernel
def p178_2 : List Key := [(696100213275001995, 10, 34, 48)]
theorem checked178_2 : p178_2.all (fun (_,x,y,z) => !possible 696100213275001995 x y z) = true := by decide +kernel
def p178_3 : List Key := [(696100213275001995, 10, 48, 34)]
theorem checked178_3 : p178_3.all (fun (_,x,y,z) => !possible 696100213275001995 x y z) = true := by decide +kernel
def p178_4 : List Key := [(696100213275001995, 34, 0, 10)]
theorem checked178_4 : p178_4.all (fun (_,x,y,z) => !possible 696100213275001995 x y z) = true := by decide +kernel
def p178_5 : List Key := [(696100213275001995, 34, 10, 0)]
theorem checked178_5 : p178_5.all (fun (_,x,y,z) => !possible 696100213275001995 x y z) = true := by decide +kernel
def p178_6 : List Key := [(696100213275001995, 48, 0, 10)]
theorem checked178_6 : p178_6.all (fun (_,x,y,z) => !possible 696100213275001995 x y z) = true := by decide +kernel
def p178_7 : List Key := [(696100213275001995, 48, 10, 0)]
theorem checked178_7 : p178_7.all (fun (_,x,y,z) => !possible 696100213275001995 x y z) = true := by decide +kernel
theorem pass178 : accepted 696100213275001995 3025437835 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 696100213275001995 3025437835 = p178_0 ++ p178_1 ++ p178_2 ++ p178_3 ++ p178_4 ++ p178_5 ++ p178_6 ++ p178_7 from by decide +kernel]
  simp only [List.all_append,checked178_0,checked178_1,checked178_2,checked178_3,checked178_4,checked178_5,checked178_6,checked178_7,Bool.and_self]
theorem donor178 {s x y z : Nat} (mark : Marked 24 s 696100213275001995 x y z) :
    LightExcluded s 24 696100213275001995 x y z := applyCheck pass178 mark
#print axioms donor178
end C24Far
