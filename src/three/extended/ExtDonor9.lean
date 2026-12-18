import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p9_0 : List Key := [(13946281851738181771, 0, 45, 62), (13946281851738181771, 0, 62, 45), (13946281851738181771, 25, 45, 62), (13946281851738181771, 25, 62, 45)]
theorem checked9_0 : p9_0.all (fun (_,x,y,z) => !possible 13946281851738181771 x y z) = true := by decide +kernel
def p9_1 : List Key := [(13946281851738181771, 45, 0, 25), (13946281851738181771, 45, 25, 0), (13946281851738181771, 62, 0, 25), (13946281851738181771, 62, 25, 0)]
theorem checked9_1 : p9_1.all (fun (_,x,y,z) => !possible 13946281851738181771 x y z) = true := by decide +kernel
theorem pass9 : accepted 13946281851738181771 508874891 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 13946281851738181771 508874891 = p9_0 ++ p9_1 from by decide +kernel]
  simp only [List.all_append,checked9_0,checked9_1,Bool.and_self]
theorem donor9 {s x y z : Nat} (mark : Marked 26 s 13946281851738181771 x y z) :
    LightExcluded 0 22 13946281851738181771 x y z := applyCheck pass9 mark
#print axioms donor9
end Q7Extend
