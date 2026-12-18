import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p384_0 : List Key := [(5270138933703128203, 0, 59, 62), (5270138933703128203, 0, 62, 59)]
theorem checked384_0 : p384_0.all (fun (_,x,y,z) => !possible 5270138933703128203 x y z) = true := by decide +kernel
def p384_1 : List Key := [(5270138933703128203, 10, 59, 62), (5270138933703128203, 10, 62, 59)]
theorem checked384_1 : p384_1.all (fun (_,x,y,z) => !possible 5270138933703128203 x y z) = true := by decide +kernel
def p384_2 : List Key := [(5270138933703128203, 59, 0, 10), (5270138933703128203, 59, 10, 0)]
theorem checked384_2 : p384_2.all (fun (_,x,y,z) => !possible 5270138933703128203 x y z) = true := by decide +kernel
def p384_3 : List Key := [(5270138933703128203, 62, 0, 10), (5270138933703128203, 62, 10, 0)]
theorem checked384_3 : p384_3.all (fun (_,x,y,z) => !possible 5270138933703128203 x y z) = true := by decide +kernel
theorem pass384 : accepted 5270138933703128203 341095563 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5270138933703128203 341095563 = p384_0 ++ p384_1 ++ p384_2 ++ p384_3 from by decide +kernel]
  simp only [List.all_append,checked384_0,checked384_1,checked384_2,checked384_3,Bool.and_self]
theorem donor384 {s x y z : Nat} (mark : Marked 24 s 5270138933703128203 x y z) :
    LightExcluded s 24 5270138933703128203 x y z := applyCheck pass384 mark
#print axioms donor384
end C24Far
