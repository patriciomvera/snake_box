import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p326_0 : List Key := [(4722977969538371723, 0, 55, 62), (4722977969538371723, 0, 62, 55)]
theorem checked326_0 : p326_0.all (fun (_,x,y,z) => !possible 4722977969538371723 x y z) = true := by decide +kernel
def p326_1 : List Key := [(4722977969538371723, 12, 55, 62), (4722977969538371723, 12, 62, 55)]
theorem checked326_1 : p326_1.all (fun (_,x,y,z) => !possible 4722977969538371723 x y z) = true := by decide +kernel
def p326_2 : List Key := [(4722977969538371723, 55, 0, 12), (4722977969538371723, 55, 12, 0)]
theorem checked326_2 : p326_2.all (fun (_,x,y,z) => !possible 4722977969538371723 x y z) = true := by decide +kernel
def p326_3 : List Key := [(4722977969538371723, 62, 0, 12), (4722977969538371723, 62, 12, 0)]
theorem checked326_3 : p326_3.all (fun (_,x,y,z) => !possible 4722977969538371723 x y z) = true := by decide +kernel
theorem pass326 : accepted 4722977969538371723 2622787723 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4722977969538371723 2622787723 = p326_0 ++ p326_1 ++ p326_2 ++ p326_3 from by decide +kernel]
  simp only [List.all_append,checked326_0,checked326_1,checked326_2,checked326_3,Bool.and_self]
theorem donor326 {s x y z : Nat} (mark : Marked 24 s 4722977969538371723 x y z) :
    LightExcluded s 24 4722977969538371723 x y z := applyCheck pass326 mark
#print axioms donor326
end C24Far
