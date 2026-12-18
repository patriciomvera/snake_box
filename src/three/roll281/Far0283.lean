import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p283_0 : List Key := [(2928777181277504651, 0, 22, 55)]
theorem checked283_0 : p283_0.all (fun (_,x,y,z) => !possible 2928777181277504651 x y z) = true := by decide +kernel
def p283_1 : List Key := [(2928777181277504651, 0, 55, 22), (2928777181277504651, 22, 0, 48)]
theorem checked283_1 : p283_1.all (fun (_,x,y,z) => !possible 2928777181277504651 x y z) = true := by decide +kernel
def p283_2 : List Key := [(2928777181277504651, 22, 48, 0), (2928777181277504651, 48, 22, 55)]
theorem checked283_2 : p283_2.all (fun (_,x,y,z) => !possible 2928777181277504651 x y z) = true := by decide +kernel
def p283_3 : List Key := [(2928777181277504651, 48, 55, 22), (2928777181277504651, 55, 0, 48)]
theorem checked283_3 : p283_3.all (fun (_,x,y,z) => !possible 2928777181277504651 x y z) = true := by decide +kernel
def p283_4 : List Key := [(2928777181277504651, 55, 48, 0)]
theorem checked283_4 : p283_4.all (fun (_,x,y,z) => !possible 2928777181277504651 x y z) = true := by decide +kernel
theorem pass283 : accepted 2928777181277504651 577898174979556491 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2928777181277504651 577898174979556491 = p283_0 ++ p283_1 ++ p283_2 ++ p283_3 ++ p283_4 from by decide +kernel]
  simp only [List.all_append,checked283_0,checked283_1,checked283_2,checked283_3,checked283_4,Bool.and_self]
theorem donor283 {s x y z : Nat} (mark : Marked 24 s 2928777181277504651 x y z) :
    LightExcluded s 24 2928777181277504651 x y z := applyCheck pass283 mark
#print axioms donor283
end C24Far
