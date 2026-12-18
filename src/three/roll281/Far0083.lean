import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p83_0 : List Key := [(260273302735704267, 0, 18, 55), (260273302735704267, 0, 55, 18)]
theorem checked83_0 : p83_0.all (fun (_,x,y,z) => !possible 260273302735704267 x y z) = true := by decide +kernel
def p83_1 : List Key := [(260273302735704267, 18, 0, 31), (260273302735704267, 18, 31, 0)]
theorem checked83_1 : p83_1.all (fun (_,x,y,z) => !possible 260273302735704267 x y z) = true := by decide +kernel
def p83_2 : List Key := [(260273302735704267, 31, 18, 55), (260273302735704267, 31, 55, 18)]
theorem checked83_2 : p83_2.all (fun (_,x,y,z) => !possible 260273302735704267 x y z) = true := by decide +kernel
def p83_3 : List Key := [(260273302735704267, 55, 0, 31), (260273302735704267, 55, 31, 0)]
theorem checked83_3 : p83_3.all (fun (_,x,y,z) => !possible 260273302735704267 x y z) = true := by decide +kernel
theorem pass83 : accepted 260273302735704267 220866805995950283 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 260273302735704267 220866805995950283 = p83_0 ++ p83_1 ++ p83_2 ++ p83_3 from by decide +kernel]
  simp only [List.all_append,checked83_0,checked83_1,checked83_2,checked83_3,Bool.and_self]
theorem donor83 {s x y z : Nat} (mark : Marked 24 s 260273302735704267 x y z) :
    LightExcluded s 24 260273302735704267 x y z := applyCheck pass83 mark
#print axioms donor83
end C24Far
