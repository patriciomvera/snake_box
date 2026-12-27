import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p357_0 : List Key := [(4876288115938980043, 62, 0, 36), (4876288115938980043, 62, 36, 0)]
theorem checked357_0 : p357_0.all (fun (_,x,y,z) => !possible 4876288115938980043 x y z) = true := by decide +kernel
theorem pass357 : accepted 4876288115938980043 264602097511592139 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4876288115938980043 264602097511592139 = p357_0 from by decide +kernel]
  exact checked357_0
theorem donor357 {s x y z : Nat} (mark : Marked 24 s 4876288115938980043 x y z) :
    LightExcluded s 24 4876288115938980043 x y z := applyCheck pass357 mark
#print axioms donor357
end C24Far
