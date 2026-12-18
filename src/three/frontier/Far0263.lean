import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p263_0 : List Key := [(2387803166257500299, 0, 36, 56), (2387803166257500299, 0, 56, 36), (2387803166257500299, 25, 36, 56), (2387803166257500299, 25, 56, 36)]
theorem checked263_0 : p263_0.all (fun (_,x,y,z) => !possible 2387803166257500299 x y z) = true := by decide +kernel
def p263_1 : List Key := [(2387803166257500299, 36, 0, 25), (2387803166257500299, 36, 25, 0), (2387803166257500299, 56, 0, 25), (2387803166257500299, 56, 25, 0)]
theorem checked263_1 : p263_1.all (fun (_,x,y,z) => !possible 2387803166257500299 x y z) = true := by decide +kernel
theorem pass263 : accepted 2387803166257500299 508874891 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2387803166257500299 508874891 = p263_0 ++ p263_1 from by decide +kernel]
  simp only [List.all_append,checked263_0,checked263_1,Bool.and_self]
theorem donor263 {s x y z : Nat} (mark : Marked 24 s 2387803166257500299 x y z) :
    LightExcluded s 24 2387803166257500299 x y z := applyCheck pass263 mark
#print axioms donor263
end C24Far
