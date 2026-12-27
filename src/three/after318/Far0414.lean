import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p414_0 : List Key := [(5281431745188627595, 0, 10, 36)]
theorem checked414_0 : p414_0.all (fun (_,x,y,z) => !possible 5281431745188627595 x y z) = true := by decide +kernel
def p414_1 : List Key := [(5281431745188627595, 0, 36, 10)]
theorem checked414_1 : p414_1.all (fun (_,x,y,z) => !possible 5281431745188627595 x y z) = true := by decide +kernel
def p414_2 : List Key := [(5281431745188627595, 10, 0, 46)]
theorem checked414_2 : p414_2.all (fun (_,x,y,z) => !possible 5281431745188627595 x y z) = true := by decide +kernel
def p414_3 : List Key := [(5281431745188627595, 10, 46, 0), (5281431745188627595, 36, 0, 46)]
theorem checked414_3 : p414_3.all (fun (_,x,y,z) => !possible 5281431745188627595 x y z) = true := by decide +kernel
def p414_4 : List Key := [(5281431745188627595, 36, 46, 0)]
theorem checked414_4 : p414_4.all (fun (_,x,y,z) => !possible 5281431745188627595 x y z) = true := by decide +kernel
def p414_5 : List Key := [(5281431745188627595, 46, 10, 36)]
theorem checked414_5 : p414_5.all (fun (_,x,y,z) => !possible 5281431745188627595 x y z) = true := by decide +kernel
def p414_6 : List Key := [(5281431745188627595, 46, 36, 10)]
theorem checked414_6 : p414_6.all (fun (_,x,y,z) => !possible 5281431745188627595 x y z) = true := by decide +kernel
theorem pass414 : accepted 5281431745188627595 4629770788372775051 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5281431745188627595 4629770788372775051 = p414_0 ++ p414_1 ++ p414_2 ++ p414_3 ++ p414_4 ++ p414_5 ++ p414_6 from by decide +kernel]
  simp only [List.all_append,checked414_0,checked414_1,checked414_2,checked414_3,checked414_4,checked414_5,checked414_6,Bool.and_self]
theorem donor414 {s x y z : Nat} (mark : Marked 24 s 5281431745188627595 x y z) :
    LightExcluded s 24 5281431745188627595 x y z := applyCheck pass414 mark
#print axioms donor414
end C24Far
