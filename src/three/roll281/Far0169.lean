import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p169_0 : List Key := [(678139621865197707, 0, 48, 51)]
theorem checked169_0 : p169_0.all (fun (_,x,y,z) => !possible 678139621865197707 x y z) = true := by decide +kernel
def p169_1 : List Key := [(678139621865197707, 0, 51, 48), (678139621865197707, 12, 48, 51)]
theorem checked169_1 : p169_1.all (fun (_,x,y,z) => !possible 678139621865197707 x y z) = true := by decide +kernel
def p169_2 : List Key := [(678139621865197707, 12, 51, 48), (678139621865197707, 48, 0, 12)]
theorem checked169_2 : p169_2.all (fun (_,x,y,z) => !possible 678139621865197707 x y z) = true := by decide +kernel
def p169_3 : List Key := [(678139621865197707, 48, 12, 0), (678139621865197707, 51, 0, 12)]
theorem checked169_3 : p169_3.all (fun (_,x,y,z) => !possible 678139621865197707 x y z) = true := by decide +kernel
def p169_4 : List Key := [(678139621865197707, 51, 12, 0)]
theorem checked169_4 : p169_4.all (fun (_,x,y,z) => !possible 678139621865197707 x y z) = true := by decide +kernel
theorem pass169 : accepted 678139621865197707 9060115938316427 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 678139621865197707 9060115938316427 = p169_0 ++ p169_1 ++ p169_2 ++ p169_3 ++ p169_4 from by decide +kernel]
  simp only [List.all_append,checked169_0,checked169_1,checked169_2,checked169_3,checked169_4,Bool.and_self]
theorem donor169 {s x y z : Nat} (mark : Marked 24 s 678139621865197707 x y z) :
    LightExcluded s 24 678139621865197707 x y z := applyCheck pass169 mark
#print axioms donor169
end C24Far
