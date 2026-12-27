import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p257_0 : List Key := [(1831340262855853195, 0, 25, 56), (1831340262855853195, 0, 56, 25)]
theorem checked257_0 : p257_0.all (fun (_,x,y,z) => !possible 1831340262855853195 x y z) = true := by decide +kernel
def p257_1 : List Key := [(1831340262855853195, 25, 0, 34), (1831340262855853195, 25, 34, 0)]
theorem checked257_1 : p257_1.all (fun (_,x,y,z) => !possible 1831340262855853195 x y z) = true := by decide +kernel
def p257_2 : List Key := [(1831340262855853195, 34, 25, 56), (1831340262855853195, 34, 56, 25)]
theorem checked257_2 : p257_2.all (fun (_,x,y,z) => !possible 1831340262855853195 x y z) = true := by decide +kernel
def p257_3 : List Key := [(1831340262855853195, 56, 0, 34)]
theorem checked257_3 : p257_3.all (fun (_,x,y,z) => !possible 1831340262855853195 x y z) = true := by decide +kernel
def p257_4 : List Key := [(1831340262855853195, 56, 34, 0)]
theorem checked257_4 : p257_4.all (fun (_,x,y,z) => !possible 1831340262855853195 x y z) = true := by decide +kernel
theorem pass257 : accepted 1831340262855853195 18014690638873739 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1831340262855853195 18014690638873739 = p257_0 ++ p257_1 ++ p257_2 ++ p257_3 ++ p257_4 from by decide +kernel]
  simp only [List.all_append,checked257_0,checked257_1,checked257_2,checked257_3,checked257_4,Bool.and_self]
theorem donor257 {s x y z : Nat} (mark : Marked 24 s 1831340262855853195 x y z) :
    LightExcluded s 24 1831340262855853195 x y z := applyCheck pass257 mark
#print axioms donor257
end C24Far
