import Edge24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p280_0 : List Key := [(2889946828076535947, 18, 0, 61), (2889946828076535947, 18, 61, 0)]
theorem checked280_0 : p280_0.all (fun (_,x,y,z) => !possible 2889946828076535947 x y z) = true := by decide +kernel
def p280_1 : List Key := [(2889946828076535947, 22, 0, 61), (2889946828076535947, 22, 61, 0)]
theorem checked280_1 : p280_1.all (fun (_,x,y,z) => !possible 2889946828076535947 x y z) = true := by decide +kernel
theorem pass280 : acceptedEdge 2889946828076535947 2889946828072079499 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show interior 2889946828076535947 2889946828072079499 = p280_0 ++ p280_1 from by decide +kernel]
  simp only [List.all_append,checked280_0,checked280_1,Bool.and_self]
theorem donor280 {s x y z : Nat} (mark : Marked 24 s 2889946828076535947 x y z) :
    LightExcluded s 24 2889946828076535947 x y z := applyEdge pass280 mark
#print axioms donor280
end C24Far
