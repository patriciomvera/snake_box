import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p154_0 : List Key := [(651678704182019211, 0, 34, 56), (651678704182019211, 0, 56, 34), (651678704182019211, 25, 34, 56)]
theorem checked154_0 : p154_0.all (fun (_,x,y,z) => !possible 651678704182019211 x y z) = true := by decide +kernel
def p154_1 : List Key := [(651678704182019211, 25, 56, 34), (651678704182019211, 34, 0, 25), (651678704182019211, 34, 25, 0), (651678704182019211, 56, 0, 25)]
theorem checked154_1 : p154_1.all (fun (_,x,y,z) => !possible 651678704182019211 x y z) = true := by decide +kernel
def p154_2 : List Key := [(651678704182019211, 56, 25, 0)]
theorem checked154_2 : p154_2.all (fun (_,x,y,z) => !possible 651678704182019211 x y z) = true := by decide +kernel
theorem pass154 : accepted 651678704182019211 645186699 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 651678704182019211 645186699 = p154_0 ++ p154_1 ++ p154_2 from by decide +kernel]
  simp only [List.all_append,checked154_0,checked154_1,checked154_2,Bool.and_self]
theorem donor154 {s x y z : Nat} (mark : Marked 24 s 651678704182019211 x y z) :
    LightExcluded s 24 651678704182019211 x y z := applyCheck pass154 mark
#print axioms donor154
end C24Far
