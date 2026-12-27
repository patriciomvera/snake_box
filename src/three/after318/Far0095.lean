import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p95_0 : List Key := [(263775401926758539, 0, 51, 53), (263775401926758539, 0, 53, 51), (263775401926758539, 48, 51, 53)]
theorem checked95_0 : p95_0.all (fun (_,x,y,z) => !possible 263775401926758539 x y z) = true := by decide +kernel
def p95_1 : List Key := [(263775401926758539, 48, 53, 51)]
theorem checked95_1 : p95_1.all (fun (_,x,y,z) => !possible 263775401926758539 x y z) = true := by decide +kernel
def p95_2 : List Key := [(263775401926758539, 51, 0, 48)]
theorem checked95_2 : p95_2.all (fun (_,x,y,z) => !possible 263775401926758539 x y z) = true := by decide +kernel
def p95_3 : List Key := [(263775401926758539, 51, 48, 0)]
theorem checked95_3 : p95_3.all (fun (_,x,y,z) => !possible 263775401926758539 x y z) = true := by decide +kernel
def p95_4 : List Key := [(263775401926758539, 53, 0, 48), (263775401926758539, 53, 48, 0)]
theorem checked95_4 : p95_4.all (fun (_,x,y,z) => !possible 263775401926758539 x y z) = true := by decide +kernel
theorem pass95 : accepted 263775401926758539 216487605839368331 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263775401926758539 216487605839368331 = p95_0 ++ p95_1 ++ p95_2 ++ p95_3 ++ p95_4 from by decide +kernel]
  simp only [List.all_append,checked95_0,checked95_1,checked95_2,checked95_3,checked95_4,Bool.and_self]
theorem donor95 {s x y z : Nat} (mark : Marked 24 s 263775401926758539 x y z) :
    LightExcluded s 24 263775401926758539 x y z := applyCheck pass95 mark
#print axioms donor95
end C24Far
