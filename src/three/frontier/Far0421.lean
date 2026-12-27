import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p421_0 : List Key := [(5305604780902887563, 0, 55, 62), (5305604780902887563, 0, 62, 55)]
theorem checked421_0 : p421_0.all (fun (_,x,y,z) => !possible 5305604780902887563 x y z) = true := by decide +kernel
def p421_1 : List Key := [(5305604780902887563, 48, 55, 62), (5305604780902887563, 48, 62, 55)]
theorem checked421_1 : p421_1.all (fun (_,x,y,z) => !possible 5305604780902887563 x y z) = true := by decide +kernel
def p421_2 : List Key := [(5305604780902887563, 55, 0, 48), (5305604780902887563, 55, 48, 0)]
theorem checked421_2 : p421_2.all (fun (_,x,y,z) => !possible 5305604780902887563 x y z) = true := by decide +kernel
def p421_3 : List Key := [(5305604780902887563, 62, 0, 48), (5305604780902887563, 62, 48, 0)]
theorem checked421_3 : p421_3.all (fun (_,x,y,z) => !possible 5305604780902887563 x y z) = true := by decide +kernel
theorem pass421 : accepted 5305604780902887563 648811916421279883 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5305604780902887563 648811916421279883 = p421_0 ++ p421_1 ++ p421_2 ++ p421_3 from by decide +kernel]
  simp only [List.all_append,checked421_0,checked421_1,checked421_2,checked421_3,Bool.and_self]
theorem donor421 {s x y z : Nat} (mark : Marked 24 s 5305604780902887563 x y z) :
    LightExcluded s 24 5305604780902887563 x y z := applyCheck pass421 mark
#print axioms donor421
end C24Far
