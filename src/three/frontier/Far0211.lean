import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p211_0 : List Key := [(1279935182730739851, 0, 49, 55), (1279935182730739851, 0, 55, 49), (1279935182730739851, 20, 49, 55)]
theorem checked211_0 : p211_0.all (fun (_,x,y,z) => !possible 1279935182730739851 x y z) = true := by decide +kernel
def p211_1 : List Key := [(1279935182730739851, 20, 55, 49), (1279935182730739851, 49, 0, 20)]
theorem checked211_1 : p211_1.all (fun (_,x,y,z) => !possible 1279935182730739851 x y z) = true := by decide +kernel
def p211_2 : List Key := [(1279935182730739851, 49, 20, 0), (1279935182730739851, 55, 0, 20), (1279935182730739851, 55, 20, 0)]
theorem checked211_2 : p211_2.all (fun (_,x,y,z) => !possible 1279935182730739851 x y z) = true := by decide +kernel
theorem pass211 : accepted 1279935182730739851 1848688779 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1279935182730739851 1848688779 = p211_0 ++ p211_1 ++ p211_2 from by decide +kernel]
  simp only [List.all_append,checked211_0,checked211_1,checked211_2,Bool.and_self]
theorem donor211 {s x y z : Nat} (mark : Marked 24 s 1279935182730739851 x y z) :
    LightExcluded s 24 1279935182730739851 x y z := applyCheck pass211 mark
#print axioms donor211
end C24Far
