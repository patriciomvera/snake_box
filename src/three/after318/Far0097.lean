import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p97_0 : List Key := [(263826097606799499, 0, 43, 51), (263826097606799499, 0, 51, 43), (263826097606799499, 43, 0, 48)]
theorem checked97_0 : p97_0.all (fun (_,x,y,z) => !possible 263826097606799499 x y z) = true := by decide +kernel
def p97_1 : List Key := [(263826097606799499, 43, 48, 0)]
theorem checked97_1 : p97_1.all (fun (_,x,y,z) => !possible 263826097606799499 x y z) = true := by decide +kernel
def p97_2 : List Key := [(263826097606799499, 48, 43, 51)]
theorem checked97_2 : p97_2.all (fun (_,x,y,z) => !possible 263826097606799499 x y z) = true := by decide +kernel
def p97_3 : List Key := [(263826097606799499, 48, 51, 43)]
theorem checked97_3 : p97_3.all (fun (_,x,y,z) => !possible 263826097606799499 x y z) = true := by decide +kernel
def p97_4 : List Key := [(263826097606799499, 51, 0, 48)]
theorem checked97_4 : p97_4.all (fun (_,x,y,z) => !possible 263826097606799499 x y z) = true := by decide +kernel
def p97_5 : List Key := [(263826097606799499, 51, 48, 0)]
theorem checked97_5 : p97_5.all (fun (_,x,y,z) => !possible 263826097606799499 x y z) = true := by decide +kernel
theorem pass97 : accepted 263826097606799499 216454257599361163 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263826097606799499 216454257599361163 = p97_0 ++ p97_1 ++ p97_2 ++ p97_3 ++ p97_4 ++ p97_5 from by decide +kernel]
  simp only [List.all_append,checked97_0,checked97_1,checked97_2,checked97_3,checked97_4,checked97_5,Bool.and_self]
theorem donor97 {s x y z : Nat} (mark : Marked 24 s 263826097606799499 x y z) :
    LightExcluded s 24 263826097606799499 x y z := applyCheck pass97 mark
#print axioms donor97
end C24Far
