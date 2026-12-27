import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p312_0 : List Key := [(3570339039136744587, 0, 21, 55), (3570339039136744587, 0, 55, 21)]
theorem checked312_0 : p312_0.all (fun (_,x,y,z) => !possible 3570339039136744587 x y z) = true := by decide +kernel
def p312_1 : List Key := [(3570339039136744587, 10, 21, 55), (3570339039136744587, 10, 55, 21)]
theorem checked312_1 : p312_1.all (fun (_,x,y,z) => !possible 3570339039136744587 x y z) = true := by decide +kernel
def p312_2 : List Key := [(3570339039136744587, 21, 0, 10), (3570339039136744587, 21, 10, 0)]
theorem checked312_2 : p312_2.all (fun (_,x,y,z) => !possible 3570339039136744587 x y z) = true := by decide +kernel
def p312_3 : List Key := [(3570339039136744587, 55, 0, 10), (3570339039136744587, 55, 10, 0)]
theorem checked312_3 : p312_3.all (fun (_,x,y,z) => !possible 3570339039136744587 x y z) = true := by decide +kernel
theorem pass312 : accepted 3570339039136744587 3530932542389650571 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3570339039136744587 3530932542389650571 = p312_0 ++ p312_1 ++ p312_2 ++ p312_3 from by decide +kernel]
  simp only [List.all_append,checked312_0,checked312_1,checked312_2,checked312_3,Bool.and_self]
theorem donor312 {s x y z : Nat} (mark : Marked 24 s 3570339039136744587 x y z) :
    LightExcluded s 24 3570339039136744587 x y z := applyCheck pass312 mark
#print axioms donor312
end C24Far
