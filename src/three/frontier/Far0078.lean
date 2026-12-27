import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p78_0 : List Key := [(255973387674883211, 0, 12, 22), (255973387674883211, 0, 22, 12), (255973387674883211, 12, 0, 55)]
theorem checked78_0 : p78_0.all (fun (_,x,y,z) => !possible 255973387674883211 x y z) = true := by decide +kernel
def p78_1 : List Key := [(255973387674883211, 12, 55, 0), (255973387674883211, 22, 0, 55), (255973387674883211, 22, 55, 0)]
theorem checked78_1 : p78_1.all (fun (_,x,y,z) => !possible 255973387674883211 x y z) = true := by decide +kernel
def p78_2 : List Key := [(255973387674883211, 55, 12, 22), (255973387674883211, 55, 22, 12)]
theorem checked78_2 : p78_2.all (fun (_,x,y,z) => !possible 255973387674883211 x y z) = true := by decide +kernel
theorem pass78 : accepted 255973387674883211 255973387401200779 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 255973387674883211 255973387401200779 = p78_0 ++ p78_1 ++ p78_2 from by decide +kernel]
  simp only [List.all_append,checked78_0,checked78_1,checked78_2,Bool.and_self]
theorem donor78 {s x y z : Nat} (mark : Marked 24 s 255973387674883211 x y z) :
    LightExcluded s 24 255973387674883211 x y z := applyCheck pass78 mark
#print axioms donor78
end C24Far
