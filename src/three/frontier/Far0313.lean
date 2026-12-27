import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p313_0 : List Key := [(3570347835229765771, 0, 21, 55), (3570347835229765771, 0, 55, 21), (3570347835229765771, 21, 0, 43)]
theorem checked313_0 : p313_0.all (fun (_,x,y,z) => !possible 3570347835229765771 x y z) = true := by decide +kernel
def p313_1 : List Key := [(3570347835229765771, 21, 43, 0), (3570347835229765771, 43, 21, 55), (3570347835229765771, 43, 55, 21)]
theorem checked313_1 : p313_1.all (fun (_,x,y,z) => !possible 3570347835229765771 x y z) = true := by decide +kernel
def p313_2 : List Key := [(3570347835229765771, 55, 0, 43), (3570347835229765771, 55, 43, 0)]
theorem checked313_2 : p313_2.all (fun (_,x,y,z) => !possible 3570347835229765771 x y z) = true := by decide +kernel
theorem pass313 : accepted 3570347835229765771 3530941338482671755 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3570347835229765771 3530941338482671755 = p313_0 ++ p313_1 ++ p313_2 from by decide +kernel]
  simp only [List.all_append,checked313_0,checked313_1,checked313_2,Bool.and_self]
theorem donor313 {s x y z : Nat} (mark : Marked 24 s 3570347835229765771 x y z) :
    LightExcluded s 24 3570347835229765771 x y z := applyCheck pass313 mark
#print axioms donor313
end C24Far
