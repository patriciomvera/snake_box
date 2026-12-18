import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p204_0 : List Key := [(1264172584034943115, 0, 38, 55), (1264172584034943115, 0, 55, 38), (1264172584034943115, 20, 38, 55)]
theorem checked204_0 : p204_0.all (fun (_,x,y,z) => !possible 1264172584034943115 x y z) = true := by decide +kernel
def p204_1 : List Key := [(1264172584034943115, 20, 55, 38), (1264172584034943115, 38, 0, 20)]
theorem checked204_1 : p204_1.all (fun (_,x,y,z) => !possible 1264172584034943115 x y z) = true := by decide +kernel
def p204_2 : List Key := [(1264172584034943115, 38, 20, 0), (1264172584034943115, 55, 0, 20), (1264172584034943115, 55, 20, 0)]
theorem checked204_2 : p204_2.all (fun (_,x,y,z) => !possible 1264172584034943115 x y z) = true := by decide +kernel
theorem pass204 : accepted 1264172584034943115 1848688779 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1264172584034943115 1848688779 = p204_0 ++ p204_1 ++ p204_2 from by decide +kernel]
  simp only [List.all_append,checked204_0,checked204_1,checked204_2,Bool.and_self]
theorem donor204 {s x y z : Nat} (mark : Marked 24 s 1264172584034943115 x y z) :
    LightExcluded s 24 1264172584034943115 x y z := applyCheck pass204 mark
#print axioms donor204
end C24Far
