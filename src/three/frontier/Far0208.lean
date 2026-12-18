import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p208_0 : List Key := [(1273426005176918155, 0, 41, 56), (1273426005176918155, 0, 56, 41)]
theorem checked208_0 : p208_0.all (fun (_,x,y,z) => !possible 1273426005176918155 x y z) = true := by decide +kernel
def p208_1 : List Key := [(1273426005176918155, 20, 41, 56), (1273426005176918155, 20, 56, 41)]
theorem checked208_1 : p208_1.all (fun (_,x,y,z) => !possible 1273426005176918155 x y z) = true := by decide +kernel
def p208_2 : List Key := [(1273426005176918155, 41, 0, 20), (1273426005176918155, 41, 20, 0)]
theorem checked208_2 : p208_2.all (fun (_,x,y,z) => !possible 1273426005176918155 x y z) = true := by decide +kernel
def p208_3 : List Key := [(1273426005176918155, 56, 0, 20), (1273426005176918155, 56, 20, 0)]
theorem checked208_3 : p208_3.all (fun (_,x,y,z) => !possible 1273426005176918155 x y z) = true := by decide +kernel
theorem pass208 : accepted 1273426005176918155 1850777739 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1273426005176918155 1850777739 = p208_0 ++ p208_1 ++ p208_2 ++ p208_3 from by decide +kernel]
  simp only [List.all_append,checked208_0,checked208_1,checked208_2,checked208_3,Bool.and_self]
theorem donor208 {s x y z : Nat} (mark : Marked 24 s 1273426005176918155 x y z) :
    LightExcluded s 24 1273426005176918155 x y z := applyCheck pass208 mark
#print axioms donor208
end C24Far
