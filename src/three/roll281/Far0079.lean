import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p79_0 : List Key := [(259710352815837387, 0, 18, 31), (259710352815837387, 0, 31, 18)]
theorem checked79_0 : p79_0.all (fun (_,x,y,z) => !possible 259710352815837387 x y z) = true := by decide +kernel
def p79_1 : List Key := [(259710352815837387, 18, 0, 55), (259710352815837387, 18, 55, 0)]
theorem checked79_1 : p79_1.all (fun (_,x,y,z) => !possible 259710352815837387 x y z) = true := by decide +kernel
def p79_2 : List Key := [(259710352815837387, 31, 0, 55), (259710352815837387, 31, 55, 0)]
theorem checked79_2 : p79_2.all (fun (_,x,y,z) => !possible 259710352815837387 x y z) = true := by decide +kernel
def p79_3 : List Key := [(259710352815837387, 55, 18, 31), (259710352815837387, 55, 31, 18)]
theorem checked79_3 : p79_3.all (fun (_,x,y,z) => !possible 259710352815837387 x y z) = true := by decide +kernel
theorem pass79 : accepted 259710352815837387 259710350466765003 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 259710352815837387 259710350466765003 = p79_0 ++ p79_1 ++ p79_2 ++ p79_3 from by decide +kernel]
  simp only [List.all_append,checked79_0,checked79_1,checked79_2,checked79_3,Bool.and_self]
theorem donor79 {s x y z : Nat} (mark : Marked 24 s 259710352815837387 x y z) :
    LightExcluded s 24 259710352815837387 x y z := applyCheck pass79 mark
#print axioms donor79
end C24Far
