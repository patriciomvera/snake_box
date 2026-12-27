import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p393_0 : List Key := [(5270701883788407947, 0, 10, 50), (5270701883788407947, 0, 50, 10), (5270701883788407947, 10, 0, 62)]
theorem checked393_0 : p393_0.all (fun (_,x,y,z) => !possible 5270701883788407947 x y z) = true := by decide +kernel
def p393_1 : List Key := [(5270701883788407947, 10, 62, 0), (5270701883788407947, 50, 0, 62)]
theorem checked393_1 : p393_1.all (fun (_,x,y,z) => !possible 5270701883788407947 x y z) = true := by decide +kernel
def p393_2 : List Key := [(5270701883788407947, 50, 62, 0), (5270701883788407947, 62, 10, 50)]
theorem checked393_2 : p393_2.all (fun (_,x,y,z) => !possible 5270701883788407947 x y z) = true := by decide +kernel
def p393_3 : List Key := [(5270701883788407947, 62, 50, 10)]
theorem checked393_3 : p393_3.all (fun (_,x,y,z) => !possible 5270701883788407947 x y z) = true := by decide +kernel
theorem pass393 : accepted 5270701883788407947 4620764067734270091 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5270701883788407947 4620764067734270091 = p393_0 ++ p393_1 ++ p393_2 ++ p393_3 from by decide +kernel]
  simp only [List.all_append,checked393_0,checked393_1,checked393_2,checked393_3,Bool.and_self]
theorem donor393 {s x y z : Nat} (mark : Marked 24 s 5270701883788407947 x y z) :
    LightExcluded s 24 5270701883788407947 x y z := applyCheck pass393 mark
#print axioms donor393
end C24Far
