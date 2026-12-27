import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p190_0 : List Key := [(1210129388506497163, 0, 48, 60), (1210129388506497163, 0, 60, 48)]
theorem checked190_0 : p190_0.all (fun (_,x,y,z) => !possible 1210129388506497163 x y z) = true := by decide +kernel
def p190_1 : List Key := [(1210129388506497163, 20, 48, 60), (1210129388506497163, 20, 60, 48)]
theorem checked190_1 : p190_1.all (fun (_,x,y,z) => !possible 1210129388506497163 x y z) = true := by decide +kernel
def p190_2 : List Key := [(1210129388506497163, 48, 0, 20), (1210129388506497163, 48, 20, 0)]
theorem checked190_2 : p190_2.all (fun (_,x,y,z) => !possible 1210129388506497163 x y z) = true := by decide +kernel
def p190_3 : List Key := [(1210129388506497163, 60, 0, 20), (1210129388506497163, 60, 20, 0)]
theorem checked190_3 : p190_3.all (fun (_,x,y,z) => !possible 1210129388506497163 x y z) = true := by decide +kernel
theorem pass190 : accepted 1210129388506497163 1848688779 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1210129388506497163 1848688779 = p190_0 ++ p190_1 ++ p190_2 ++ p190_3 from by decide +kernel]
  simp only [List.all_append,checked190_0,checked190_1,checked190_2,checked190_3,Bool.and_self]
theorem donor190 {s x y z : Nat} (mark : Marked 24 s 1210129388506497163 x y z) :
    LightExcluded s 24 1210129388506497163 x y z := applyCheck pass190 mark
#print axioms donor190
end C24Far
