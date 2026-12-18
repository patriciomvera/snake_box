import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p314_0 : List Key := [(3570349896814067851, 0, 21, 55), (3570349896814067851, 0, 55, 21)]
theorem checked314_0 : p314_0.all (fun (_,x,y,z) => !possible 3570349896814067851 x y z) = true := by decide +kernel
def p314_1 : List Key := [(3570349896814067851, 21, 0, 36), (3570349896814067851, 21, 36, 0)]
theorem checked314_1 : p314_1.all (fun (_,x,y,z) => !possible 3570349896814067851 x y z) = true := by decide +kernel
def p314_2 : List Key := [(3570349896814067851, 36, 21, 55)]
theorem checked314_2 : p314_2.all (fun (_,x,y,z) => !possible 3570349896814067851 x y z) = true := by decide +kernel
def p314_3 : List Key := [(3570349896814067851, 36, 55, 21), (3570349896814067851, 55, 0, 36)]
theorem checked314_3 : p314_3.all (fun (_,x,y,z) => !possible 3570349896814067851 x y z) = true := by decide +kernel
def p314_4 : List Key := [(3570349896814067851, 55, 36, 0)]
theorem checked314_4 : p314_4.all (fun (_,x,y,z) => !possible 3570349896814067851 x y z) = true := by decide +kernel
theorem pass314 : accepted 3570349896814067851 3530943400066973835 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3570349896814067851 3530943400066973835 = p314_0 ++ p314_1 ++ p314_2 ++ p314_3 ++ p314_4 from by decide +kernel]
  simp only [List.all_append,checked314_0,checked314_1,checked314_2,checked314_3,checked314_4,Bool.and_self]
theorem donor314 {s x y z : Nat} (mark : Marked 24 s 3570349896814067851 x y z) :
    LightExcluded s 24 3570349896814067851 x y z := applyCheck pass314 mark
#print axioms donor314
end C24Far
