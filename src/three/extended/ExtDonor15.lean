import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p15_0 : List Key := [(15099456244289684619, 0, 37, 43), (15099456244289684619, 0, 43, 37), (15099456244289684619, 22, 37, 43), (15099456244289684619, 22, 43, 37), (15099456244289684619, 37, 0, 22), (15099456244289684619, 37, 22, 0)]
theorem checked15_0 : p15_0.all (fun (_,x,y,z) => !possible 15099456244289684619 x y z) = true := by decide +kernel
def p15_1 : List Key := [(15099456244289684619, 43, 0, 22), (15099456244289684619, 43, 22, 0)]
theorem checked15_1 : p15_1.all (fun (_,x,y,z) => !possible 15099456244289684619 x y z) = true := by decide +kernel
theorem pass15 : accepted 15099456244289684619 779142283 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 15099456244289684619 779142283 = p15_0 ++ p15_1 from by decide +kernel]
  simp only [List.all_append,checked15_0,checked15_1,Bool.and_self]
theorem donor15 {s x y z : Nat} (mark : Marked 26 s 15099456244289684619 x y z) :
    LightExcluded 0 22 15099456244289684619 x y z := applyCheck pass15 mark
#print axioms donor15
end Q7Extend
