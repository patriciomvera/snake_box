import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p182_0 : List Key := [(808735215215481995, 0, 22, 38), (808735215215481995, 0, 38, 22)]
theorem checked182_0 : p182_0.all (fun (_,x,y,z) => !possible 808735215215481995 x y z) = true := by decide +kernel
def p182_1 : List Key := [(808735215215481995, 22, 0, 51), (808735215215481995, 22, 51, 0), (808735215215481995, 38, 0, 51), (808735215215481995, 38, 51, 0)]
theorem checked182_1 : p182_1.all (fun (_,x,y,z) => !possible 808735215215481995 x y z) = true := by decide +kernel
def p182_2 : List Key := [(808735215215481995, 51, 22, 38)]
theorem checked182_2 : p182_2.all (fun (_,x,y,z) => !possible 808735215215481995 x y z) = true := by decide +kernel
def p182_3 : List Key := [(808735215215481995, 51, 38, 22)]
theorem checked182_3 : p182_3.all (fun (_,x,y,z) => !possible 808735215215481995 x y z) = true := by decide +kernel
theorem pass182 : accepted 808735215215481995 808730525039628427 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 808735215215481995 808730525039628427 = p182_0 ++ p182_1 ++ p182_2 ++ p182_3 from by decide +kernel]
  simp only [List.all_append,checked182_0,checked182_1,checked182_2,checked182_3,Bool.and_self]
theorem donor182 {s x y z : Nat} (mark : Marked 24 s 808735215215481995 x y z) :
    LightExcluded s 24 808735215215481995 x y z := applyCheck pass182 mark
#print axioms donor182
end C24Far
