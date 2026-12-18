import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p155_0 : List Key := [(651678704448357515, 0, 34, 56), (651678704448357515, 0, 56, 34), (651678704448357515, 25, 34, 56)]
theorem checked155_0 : p155_0.all (fun (_,x,y,z) => !possible 651678704448357515 x y z) = true := by decide +kernel
def p155_1 : List Key := [(651678704448357515, 25, 56, 34), (651678704448357515, 34, 0, 25), (651678704448357515, 34, 25, 0), (651678704448357515, 56, 0, 25)]
theorem checked155_1 : p155_1.all (fun (_,x,y,z) => !possible 651678704448357515 x y z) = true := by decide +kernel
def p155_2 : List Key := [(651678704448357515, 56, 25, 0)]
theorem checked155_2 : p155_2.all (fun (_,x,y,z) => !possible 651678704448357515 x y z) = true := by decide +kernel
theorem pass155 : accepted 651678704448357515 911525003 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 651678704448357515 911525003 = p155_0 ++ p155_1 ++ p155_2 from by decide +kernel]
  simp only [List.all_append,checked155_0,checked155_1,checked155_2,Bool.and_self]
theorem donor155 {s x y z : Nat} (mark : Marked 24 s 651678704448357515 x y z) :
    LightExcluded s 24 651678704448357515 x y z := applyCheck pass155 mark
#print axioms donor155
end C24Far
