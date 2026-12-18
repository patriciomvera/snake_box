import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p353_0 : List Key := [(4856759466297938123, 0, 31, 62), (4856759466297938123, 0, 62, 31), (4856759466297938123, 31, 0, 45)]
theorem checked353_0 : p353_0.all (fun (_,x,y,z) => !possible 4856759466297938123 x y z) = true := by decide +kernel
def p353_1 : List Key := [(4856759466297938123, 31, 45, 0), (4856759466297938123, 45, 31, 62)]
theorem checked353_1 : p353_1.all (fun (_,x,y,z) => !possible 4856759466297938123 x y z) = true := by decide +kernel
def p353_2 : List Key := [(4856759466297938123, 45, 62, 31), (4856759466297938123, 62, 0, 45), (4856759466297938123, 62, 45, 0)]
theorem checked353_2 : p353_2.all (fun (_,x,y,z) => !possible 4856759466297938123 x y z) = true := by decide +kernel
theorem pass353 : accepted 4856759466297938123 225933147105153227 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4856759466297938123 225933147105153227 = p353_0 ++ p353_1 ++ p353_2 from by decide +kernel]
  simp only [List.all_append,checked353_0,checked353_1,checked353_2,Bool.and_self]
theorem donor353 {s x y z : Nat} (mark : Marked 24 s 4856759466297938123 x y z) :
    LightExcluded s 24 4856759466297938123 x y z := applyCheck pass353 mark
#print axioms donor353
end C24Far
