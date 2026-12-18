import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p382_0 : List Key := [(5270138882297737355, 0, 34, 62), (5270138882297737355, 0, 62, 34), (5270138882297737355, 34, 0, 37)]
theorem checked382_0 : p382_0.all (fun (_,x,y,z) => !possible 5270138882297737355 x y z) = true := by decide +kernel
def p382_1 : List Key := [(5270138882297737355, 34, 37, 0), (5270138882297737355, 37, 34, 62), (5270138882297737355, 37, 62, 34), (5270138882297737355, 62, 0, 37), (5270138882297737355, 62, 37, 0)]
theorem checked382_1 : p382_1.all (fun (_,x,y,z) => !possible 5270138882297737355 x y z) = true := by decide +kernel
theorem pass382 : accepted 5270138882297737355 658382203068395659 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5270138882297737355 658382203068395659 = p382_0 ++ p382_1 from by decide +kernel]
  simp only [List.all_append,checked382_0,checked382_1,Bool.and_self]
theorem donor382 {s x y z : Nat} (mark : Marked 24 s 5270138882297737355 x y z) :
    LightExcluded s 24 5270138882297737355 x y z := applyCheck pass382 mark
#print axioms donor382
end C24Far
