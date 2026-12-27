import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p324_0 : List Key := [(4711660368358068363, 0, 34, 56), (4711660368358068363, 0, 56, 34), (4711660368358068363, 34, 0, 62)]
theorem checked324_0 : p324_0.all (fun (_,x,y,z) => !possible 4711660368358068363 x y z) = true := by decide +kernel
def p324_1 : List Key := [(4711660368358068363, 34, 62, 0), (4711660368358068363, 56, 0, 62), (4711660368358068363, 56, 62, 0)]
theorem checked324_1 : p324_1.all (fun (_,x,y,z) => !possible 4711660368358068363 x y z) = true := by decide +kernel
def p324_2 : List Key := [(4711660368358068363, 62, 34, 56), (4711660368358068363, 62, 56, 34)]
theorem checked324_2 : p324_2.all (fun (_,x,y,z) => !possible 4711660368358068363 x y z) = true := by decide +kernel
theorem pass324 : accepted 4711660368358068363 4629700417981567115 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4711660368358068363 4629700417981567115 = p324_0 ++ p324_1 ++ p324_2 from by decide +kernel]
  simp only [List.all_append,checked324_0,checked324_1,checked324_2,Bool.and_self]
theorem donor324 {s x y z : Nat} (mark : Marked 24 s 4711660368358068363 x y z) :
    LightExcluded s 24 4711660368358068363 x y z := applyCheck pass324 mark
#print axioms donor324
end C24Far
