import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p422_0 : List Key := [(5305604781439754379, 0, 55, 62)]
theorem checked422_0 : p422_0.all (fun (_,x,y,z) => !possible 5305604781439754379 x y z) = true := by decide +kernel
def p422_1 : List Key := [(5305604781439754379, 0, 62, 55), (5305604781439754379, 48, 55, 62)]
theorem checked422_1 : p422_1.all (fun (_,x,y,z) => !possible 5305604781439754379 x y z) = true := by decide +kernel
def p422_2 : List Key := [(5305604781439754379, 48, 62, 55), (5305604781439754379, 55, 0, 48)]
theorem checked422_2 : p422_2.all (fun (_,x,y,z) => !possible 5305604781439754379 x y z) = true := by decide +kernel
def p422_3 : List Key := [(5305604781439754379, 55, 48, 0)]
theorem checked422_3 : p422_3.all (fun (_,x,y,z) => !possible 5305604781439754379 x y z) = true := by decide +kernel
def p422_4 : List Key := [(5305604781439754379, 62, 0, 48)]
theorem checked422_4 : p422_4.all (fun (_,x,y,z) => !possible 5305604781439754379 x y z) = true := by decide +kernel
def p422_5 : List Key := [(5305604781439754379, 62, 48, 0)]
theorem checked422_5 : p422_5.all (fun (_,x,y,z) => !possible 5305604781439754379 x y z) = true := by decide +kernel
theorem pass422 : accepted 5305604781439754379 648811916958146699 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5305604781439754379 648811916958146699 = p422_0 ++ p422_1 ++ p422_2 ++ p422_3 ++ p422_4 ++ p422_5 from by decide +kernel]
  simp only [List.all_append,checked422_0,checked422_1,checked422_2,checked422_3,checked422_4,checked422_5,Bool.and_self]
theorem donor422 {s x y z : Nat} (mark : Marked 24 s 5305604781439754379 x y z) :
    LightExcluded s 24 5305604781439754379 x y z := applyCheck pass422 mark
#print axioms donor422
end C24Far
