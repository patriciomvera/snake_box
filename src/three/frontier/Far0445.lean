import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p445_0 : List Key := [(5840081798695011467, 0, 51, 62), (5840081798695011467, 0, 62, 51), (5840081798695011467, 22, 51, 62), (5840081798695011467, 22, 62, 51), (5840081798695011467, 51, 0, 22), (5840081798695011467, 51, 22, 0)]
theorem checked445_0 : p445_0.all (fun (_,x,y,z) => !possible 5840081798695011467 x y z) = true := by decide +kernel
def p445_1 : List Key := [(5840081798695011467, 62, 0, 22), (5840081798695011467, 62, 22, 0)]
theorem checked445_1 : p445_1.all (fun (_,x,y,z) => !possible 5840081798695011467 x y z) = true := by decide +kernel
theorem pass445 : accepted 5840081798695011467 779142283 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5840081798695011467 779142283 = p445_0 ++ p445_1 from by decide +kernel]
  simp only [List.all_append,checked445_0,checked445_1,Bool.and_self]
theorem donor445 {s x y z : Nat} (mark : Marked 24 s 5840081798695011467 x y z) :
    LightExcluded s 24 5840081798695011467 x y z := applyCheck pass445 mark
#print axioms donor445
end C24Far
