import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p448_0 : List Key := [(5846532633413329035, 0, 41, 62), (5846532633413329035, 0, 62, 41), (5846532633413329035, 20, 41, 62), (5846532633413329035, 20, 62, 41)]
theorem checked448_0 : p448_0.all (fun (_,x,y,z) => !possible 5846532633413329035 x y z) = true := by decide +kernel
def p448_1 : List Key := [(5846532633413329035, 41, 0, 20), (5846532633413329035, 41, 20, 0)]
theorem checked448_1 : p448_1.all (fun (_,x,y,z) => !possible 5846532633413329035 x y z) = true := by decide +kernel
def p448_2 : List Key := [(5846532633413329035, 62, 0, 20), (5846532633413329035, 62, 20, 0)]
theorem checked448_2 : p448_2.all (fun (_,x,y,z) => !possible 5846532633413329035 x y z) = true := by decide +kernel
theorem pass448 : accepted 5846532633413329035 777298059 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5846532633413329035 777298059 = p448_0 ++ p448_1 ++ p448_2 from by decide +kernel]
  simp only [List.all_append,checked448_0,checked448_1,checked448_2,Bool.and_self]
theorem donor448 {s x y z : Nat} (mark : Marked 24 s 5846532633413329035 x y z) :
    LightExcluded s 24 5846532633413329035 x y z := applyCheck pass448 mark
#print axioms donor448
end C24Far
