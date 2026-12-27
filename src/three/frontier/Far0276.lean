import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p276_0 : List Key := [(2561814197863224459, 0, 12, 21), (2561814197863224459, 0, 21, 12)]
theorem checked276_0 : p276_0.all (fun (_,x,y,z) => !possible 2561814197863224459 x y z) = true := by decide +kernel
def p276_1 : List Key := [(2561814197863224459, 12, 0, 55), (2561814197863224459, 12, 55, 0)]
theorem checked276_1 : p276_1.all (fun (_,x,y,z) => !possible 2561814197863224459 x y z) = true := by decide +kernel
def p276_2 : List Key := [(2561814197863224459, 21, 0, 55), (2561814197863224459, 21, 55, 0)]
theorem checked276_2 : p276_2.all (fun (_,x,y,z) => !possible 2561814197863224459 x y z) = true := by decide +kernel
def p276_3 : List Key := [(2561814197863224459, 55, 12, 21), (2561814197863224459, 55, 21, 12)]
theorem checked276_3 : p276_3.all (fun (_,x,y,z) => !possible 2561814197863224459 x y z) = true := by decide +kernel
theorem pass276 : accepted 2561814197863224459 2561814197591639179 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2561814197863224459 2561814197591639179 = p276_0 ++ p276_1 ++ p276_2 ++ p276_3 from by decide +kernel]
  simp only [List.all_append,checked276_0,checked276_1,checked276_2,checked276_3,Bool.and_self]
theorem donor276 {s x y z : Nat} (mark : Marked 24 s 2561814197863224459 x y z) :
    LightExcluded s 24 2561814197863224459 x y z := applyCheck pass276 mark
#print axioms donor276
end C24Far
