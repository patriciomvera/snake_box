import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p309_0 : List Key := [(3534873192071201931, 0, 21, 49), (3534873192071201931, 0, 49, 21)]
theorem checked309_0 : p309_0.all (fun (_,x,y,z) => !possible 3534873192071201931 x y z) = true := by decide +kernel
def p309_1 : List Key := [(3534873192071201931, 10, 21, 49)]
theorem checked309_1 : p309_1.all (fun (_,x,y,z) => !possible 3534873192071201931 x y z) = true := by decide +kernel
def p309_2 : List Key := [(3534873192071201931, 10, 49, 21)]
theorem checked309_2 : p309_2.all (fun (_,x,y,z) => !possible 3534873192071201931 x y z) = true := by decide +kernel
def p309_3 : List Key := [(3534873192071201931, 21, 0, 10), (3534873192071201931, 21, 10, 0)]
theorem checked309_3 : p309_3.all (fun (_,x,y,z) => !possible 3534873192071201931 x y z) = true := by decide +kernel
def p309_4 : List Key := [(3534873192071201931, 49, 0, 10)]
theorem checked309_4 : p309_4.all (fun (_,x,y,z) => !possible 3534873192071201931 x y z) = true := by decide +kernel
def p309_5 : List Key := [(3534873192071201931, 49, 10, 0)]
theorem checked309_5 : p309_5.all (fun (_,x,y,z) => !possible 3534873192071201931 x y z) = true := by decide +kernel
theorem pass309 : accepted 3534873192071201931 3530932542389650571 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3534873192071201931 3530932542389650571 = p309_0 ++ p309_1 ++ p309_2 ++ p309_3 ++ p309_4 ++ p309_5 from by decide +kernel]
  simp only [List.all_append,checked309_0,checked309_1,checked309_2,checked309_3,checked309_4,checked309_5,Bool.and_self]
theorem donor309 {s x y z : Nat} (mark : Marked 24 s 3534873192071201931 x y z) :
    LightExcluded s 24 3534873192071201931 x y z := applyCheck pass309 mark
#print axioms donor309
end C24Far
