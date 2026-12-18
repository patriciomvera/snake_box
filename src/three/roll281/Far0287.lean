import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p287_0 : List Key := [(2957503159369778315, 0, 40, 43), (2957503159369778315, 0, 43, 40)]
theorem checked287_0 : p287_0.all (fun (_,x,y,z) => !possible 2957503159369778315 x y z) = true := by decide +kernel
def p287_1 : List Key := [(2957503159369778315, 34, 40, 43)]
theorem checked287_1 : p287_1.all (fun (_,x,y,z) => !possible 2957503159369778315 x y z) = true := by decide +kernel
def p287_2 : List Key := [(2957503159369778315, 34, 43, 40)]
theorem checked287_2 : p287_2.all (fun (_,x,y,z) => !possible 2957503159369778315 x y z) = true := by decide +kernel
def p287_3 : List Key := [(2957503159369778315, 40, 0, 34)]
theorem checked287_3 : p287_3.all (fun (_,x,y,z) => !possible 2957503159369778315 x y z) = true := by decide +kernel
def p287_4 : List Key := [(2957503159369778315, 40, 34, 0)]
theorem checked287_4 : p287_4.all (fun (_,x,y,z) => !possible 2957503159369778315 x y z) = true := by decide +kernel
def p287_5 : List Key := [(2957503159369778315, 43, 0, 34)]
theorem checked287_5 : p287_5.all (fun (_,x,y,z) => !possible 2957503159369778315 x y z) = true := by decide +kernel
def p287_6 : List Key := [(2957503159369778315, 43, 34, 0)]
theorem checked287_6 : p287_6.all (fun (_,x,y,z) => !possible 2957503159369778315 x y z) = true := by decide +kernel
theorem pass287 : accepted 2957503159369778315 2305878692679959691 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2957503159369778315 2305878692679959691 = p287_0 ++ p287_1 ++ p287_2 ++ p287_3 ++ p287_4 ++ p287_5 ++ p287_6 from by decide +kernel]
  simp only [List.all_append,checked287_0,checked287_1,checked287_2,checked287_3,checked287_4,checked287_5,checked287_6,Bool.and_self]
theorem donor287 {s x y z : Nat} (mark : Marked 24 s 2957503159369778315 x y z) :
    LightExcluded s 24 2957503159369778315 x y z := applyCheck pass287 mark
#print axioms donor287
end C24Far
