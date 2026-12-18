import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p183_0 : List Key := [(840260343888643211, 0, 48, 53)]
theorem checked183_0 : p183_0.all (fun (_,x,y,z) => !possible 840260343888643211 x y z) = true := by decide +kernel
def p183_1 : List Key := [(840260343888643211, 0, 53, 48)]
theorem checked183_1 : p183_1.all (fun (_,x,y,z) => !possible 840260343888643211 x y z) = true := by decide +kernel
def p183_2 : List Key := [(840260343888643211, 45, 48, 53)]
theorem checked183_2 : p183_2.all (fun (_,x,y,z) => !possible 840260343888643211 x y z) = true := by decide +kernel
def p183_3 : List Key := [(840260343888643211, 45, 53, 48)]
theorem checked183_3 : p183_3.all (fun (_,x,y,z) => !possible 840260343888643211 x y z) = true := by decide +kernel
def p183_4 : List Key := [(840260343888643211, 48, 0, 45), (840260343888643211, 48, 45, 0)]
theorem checked183_4 : p183_4.all (fun (_,x,y,z) => !possible 840260343888643211 x y z) = true := by decide +kernel
def p183_5 : List Key := [(840260343888643211, 53, 0, 45), (840260343888643211, 53, 45, 0)]
theorem checked183_5 : p183_5.all (fun (_,x,y,z) => !possible 840260343888643211 x y z) = true := by decide +kernel
theorem pass183 : accepted 840260343888643211 57538407335051 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 840260343888643211 57538407335051 = p183_0 ++ p183_1 ++ p183_2 ++ p183_3 ++ p183_4 ++ p183_5 from by decide +kernel]
  simp only [List.all_append,checked183_0,checked183_1,checked183_2,checked183_3,checked183_4,checked183_5,Bool.and_self]
theorem donor183 {s x y z : Nat} (mark : Marked 24 s 840260343888643211 x y z) :
    LightExcluded s 24 840260343888643211 x y z := applyCheck pass183 mark
#print axioms donor183
end C24Far
