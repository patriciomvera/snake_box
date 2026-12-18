import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p228_0 : List Key := [(1282176124867100811, 0, 37, 42), (1282176124867100811, 0, 42, 37), (1282176124867100811, 20, 37, 42), (1282176124867100811, 20, 42, 37)]
theorem checked228_0 : p228_0.all (fun (_,x,y,z) => !possible 1282176124867100811 x y z) = true := by decide +kernel
def p228_1 : List Key := [(1282176124867100811, 37, 0, 20), (1282176124867100811, 37, 20, 0)]
theorem checked228_1 : p228_1.all (fun (_,x,y,z) => !possible 1282176124867100811 x y z) = true := by decide +kernel
def p228_2 : List Key := [(1282176124867100811, 42, 0, 20), (1282176124867100811, 42, 20, 0)]
theorem checked228_2 : p228_2.all (fun (_,x,y,z) => !possible 1282176124867100811 x y z) = true := by decide +kernel
theorem pass228 : accepted 1282176124867100811 1848688779 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1282176124867100811 1848688779 = p228_0 ++ p228_1 ++ p228_2 from by decide +kernel]
  simp only [List.all_append,checked228_0,checked228_1,checked228_2,Bool.and_self]
theorem donor228 {s x y z : Nat} (mark : Marked 24 s 1282176124867100811 x y z) :
    LightExcluded s 24 1282176124867100811 x y z := applyCheck pass228 mark
#print axioms donor228
end C24Far
