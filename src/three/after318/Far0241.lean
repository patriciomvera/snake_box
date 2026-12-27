import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p241_0 : List Key := [(1804578357135851659, 0, 41, 42), (1804578357135851659, 0, 42, 41), (1804578357135851659, 41, 0, 60), (1804578357135851659, 41, 60, 0)]
theorem checked241_0 : p241_0.all (fun (_,x,y,z) => !possible 1804578357135851659 x y z) = true := by decide +kernel
def p241_1 : List Key := [(1804578357135851659, 42, 0, 60), (1804578357135851659, 42, 60, 0), (1804578357135851659, 60, 41, 42)]
theorem checked241_1 : p241_1.all (fun (_,x,y,z) => !possible 1804578357135851659 x y z) = true := by decide +kernel
def p241_2 : List Key := [(1804578357135851659, 60, 42, 41)]
theorem checked241_2 : p241_2.all (fun (_,x,y,z) => !possible 1804578357135851659 x y z) = true := by decide +kernel
theorem pass241 : accepted 1804578357135851659 1804536077477789835 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1804578357135851659 1804536077477789835 = p241_0 ++ p241_1 ++ p241_2 from by decide +kernel]
  simp only [List.all_append,checked241_0,checked241_1,checked241_2,Bool.and_self]
theorem donor241 {s x y z : Nat} (mark : Marked 24 s 1804578357135851659 x y z) :
    LightExcluded s 24 1804578357135851659 x y z := applyCheck pass241 mark
#print axioms donor241
end C24Far
