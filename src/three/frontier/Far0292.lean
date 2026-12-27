import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p292_0 : List Key := [(2965914423322264715, 0, 48, 51), (2965914423322264715, 0, 51, 48)]
theorem checked292_0 : p292_0.all (fun (_,x,y,z) => !possible 2965914423322264715 x y z) = true := by decide +kernel
def p292_1 : List Key := [(2965914423322264715, 34, 48, 51)]
theorem checked292_1 : p292_1.all (fun (_,x,y,z) => !possible 2965914423322264715 x y z) = true := by decide +kernel
def p292_2 : List Key := [(2965914423322264715, 34, 51, 48)]
theorem checked292_2 : p292_2.all (fun (_,x,y,z) => !possible 2965914423322264715 x y z) = true := by decide +kernel
def p292_3 : List Key := [(2965914423322264715, 48, 0, 34)]
theorem checked292_3 : p292_3.all (fun (_,x,y,z) => !possible 2965914423322264715 x y z) = true := by decide +kernel
def p292_4 : List Key := [(2965914423322264715, 48, 34, 0)]
theorem checked292_4 : p292_4.all (fun (_,x,y,z) => !possible 2965914423322264715 x y z) = true := by decide +kernel
def p292_5 : List Key := [(2965914423322264715, 51, 0, 34)]
theorem checked292_5 : p292_5.all (fun (_,x,y,z) => !possible 2965914423322264715 x y z) = true := by decide +kernel
def p292_6 : List Key := [(2965914423322264715, 51, 34, 0)]
theorem checked292_6 : p292_6.all (fun (_,x,y,z) => !possible 2965914423322264715 x y z) = true := by decide +kernel
theorem pass292 : accepted 2965914423322264715 2314850707562611851 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2965914423322264715 2314850707562611851 = p292_0 ++ p292_1 ++ p292_2 ++ p292_3 ++ p292_4 ++ p292_5 ++ p292_6 from by decide +kernel]
  simp only [List.all_append,checked292_0,checked292_1,checked292_2,checked292_3,checked292_4,checked292_5,checked292_6,Bool.and_self]
theorem donor292 {s x y z : Nat} (mark : Marked 24 s 2965914423322264715 x y z) :
    LightExcluded s 24 2965914423322264715 x y z := applyCheck pass292 mark
#print axioms donor292
end C24Far
