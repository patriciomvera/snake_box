import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p0_0 : List Key := [(6416268772469163147, 0, 34, 62), (6416268772469163147, 0, 62, 34), (6416268772469163147, 25, 34, 62)]
theorem checked0_0 : p0_0.all (fun (_,x,y,z) => !possible 6416268772469163147 x y z) = true := by decide +kernel
def p0_1 : List Key := [(6416268772469163147, 25, 62, 34), (6416268772469163147, 34, 0, 25), (6416268772469163147, 34, 25, 0)]
theorem checked0_1 : p0_1.all (fun (_,x,y,z) => !possible 6416268772469163147 x y z) = true := by decide +kernel
def p0_2 : List Key := [(6416268772469163147, 62, 0, 25), (6416268772469163147, 62, 25, 0)]
theorem checked0_2 : p0_2.all (fun (_,x,y,z) => !possible 6416268772469163147 x y z) = true := by decide +kernel
theorem pass0 : accepted 6416268772469163147 645186699 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 6416268772469163147 645186699 = p0_0 ++ p0_1 ++ p0_2 from by decide +kernel]
  simp only [List.all_append,checked0_0,checked0_1,checked0_2,Bool.and_self]
theorem donor0 {s x y z : Nat} (mark : Marked 26 s 6416268772469163147 x y z) :
    LightExcluded 0 22 6416268772469163147 x y z := applyCheck pass0 mark
#print axioms donor0
end Q7Extend
