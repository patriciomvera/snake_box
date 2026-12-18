import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p28_0 : List Key := [(118569480853161099, 0, 10, 38), (118569480853161099, 0, 38, 10)]
theorem checked28_0 : p28_0.all (fun (_,x,y,z) => !possible 118569480853161099 x y z) = true := by decide +kernel
def p28_1 : List Key := [(118569480853161099, 10, 0, 55), (118569480853161099, 10, 55, 0)]
theorem checked28_1 : p28_1.all (fun (_,x,y,z) => !possible 118569480853161099 x y z) = true := by decide +kernel
def p28_2 : List Key := [(118569480853161099, 38, 0, 55), (118569480853161099, 38, 55, 0)]
theorem checked28_2 : p28_2.all (fun (_,x,y,z) => !possible 118569480853161099 x y z) = true := by decide +kernel
def p28_3 : List Key := [(118569480853161099, 55, 10, 38), (118569480853161099, 55, 38, 10)]
theorem checked28_3 : p28_3.all (fun (_,x,y,z) => !possible 118569480853161099 x y z) = true := by decide +kernel
theorem pass28 : accepted 118569480853161099 118500967534854283 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 118569480853161099 118500967534854283 = p28_0 ++ p28_1 ++ p28_2 ++ p28_3 from by decide +kernel]
  simp only [List.all_append,checked28_0,checked28_1,checked28_2,checked28_3,Bool.and_self]
theorem donor28 {s x y z : Nat} (mark : Marked 24 s 118569480853161099 x y z) :
    LightExcluded s 24 118569480853161099 x y z := applyCheck pass28 mark
#print axioms donor28
end C24Far
