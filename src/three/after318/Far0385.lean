import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p385_0 : List Key := [(5270138934239995019, 0, 59, 62), (5270138934239995019, 0, 62, 59)]
theorem checked385_0 : p385_0.all (fun (_,x,y,z) => !possible 5270138934239995019 x y z) = true := by decide +kernel
def p385_1 : List Key := [(5270138934239995019, 10, 59, 62), (5270138934239995019, 10, 62, 59)]
theorem checked385_1 : p385_1.all (fun (_,x,y,z) => !possible 5270138934239995019 x y z) = true := by decide +kernel
def p385_2 : List Key := [(5270138934239995019, 59, 0, 10)]
theorem checked385_2 : p385_2.all (fun (_,x,y,z) => !possible 5270138934239995019 x y z) = true := by decide +kernel
def p385_3 : List Key := [(5270138934239995019, 59, 10, 0), (5270138934239995019, 62, 0, 10)]
theorem checked385_3 : p385_3.all (fun (_,x,y,z) => !possible 5270138934239995019 x y z) = true := by decide +kernel
def p385_4 : List Key := [(5270138934239995019, 62, 10, 0)]
theorem checked385_4 : p385_4.all (fun (_,x,y,z) => !possible 5270138934239995019 x y z) = true := by decide +kernel
theorem pass385 : accepted 5270138934239995019 877962379 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5270138934239995019 877962379 = p385_0 ++ p385_1 ++ p385_2 ++ p385_3 ++ p385_4 from by decide +kernel]
  simp only [List.all_append,checked385_0,checked385_1,checked385_2,checked385_3,checked385_4,Bool.and_self]
theorem donor385 {s x y z : Nat} (mark : Marked 24 s 5270138934239995019 x y z) :
    LightExcluded s 24 5270138934239995019 x y z := applyCheck pass385 mark
#print axioms donor385
end C24Far
