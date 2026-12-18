import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p164_0 : List Key := [(669693036102456459, 0, 10, 12)]
theorem checked164_0 : p164_0.all (fun (_,x,y,z) => !possible 669693036102456459 x y z) = true := by decide +kernel
def p164_1 : List Key := [(669693036102456459, 0, 12, 10)]
theorem checked164_1 : p164_1.all (fun (_,x,y,z) => !possible 669693036102456459 x y z) = true := by decide +kernel
def p164_2 : List Key := [(669693036102456459, 10, 0, 34)]
theorem checked164_2 : p164_2.all (fun (_,x,y,z) => !possible 669693036102456459 x y z) = true := by decide +kernel
def p164_3 : List Key := [(669693036102456459, 10, 34, 0)]
theorem checked164_3 : p164_3.all (fun (_,x,y,z) => !possible 669693036102456459 x y z) = true := by decide +kernel
def p164_4 : List Key := [(669693036102456459, 12, 0, 34)]
theorem checked164_4 : p164_4.all (fun (_,x,y,z) => !possible 669693036102456459 x y z) = true := by decide +kernel
def p164_5 : List Key := [(669693036102456459, 12, 34, 0)]
theorem checked164_5 : p164_5.all (fun (_,x,y,z) => !possible 669693036102456459 x y z) = true := by decide +kernel
def p164_6 : List Key := [(669693036102456459, 34, 10, 12)]
theorem checked164_6 : p164_6.all (fun (_,x,y,z) => !possible 669693036102456459 x y z) = true := by decide +kernel
def p164_7 : List Key := [(669693036102456459, 34, 12, 10)]
theorem checked164_7 : p164_7.all (fun (_,x,y,z) => !possible 669693036102456459 x y z) = true := by decide +kernel
theorem pass164 : accepted 669693036102456459 18014693258985611 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 669693036102456459 18014693258985611 = p164_0 ++ p164_1 ++ p164_2 ++ p164_3 ++ p164_4 ++ p164_5 ++ p164_6 ++ p164_7 from by decide +kernel]
  simp only [List.all_append,checked164_0,checked164_1,checked164_2,checked164_3,checked164_4,checked164_5,checked164_6,checked164_7,Bool.and_self]
theorem donor164 {s x y z : Nat} (mark : Marked 24 s 669693036102456459 x y z) :
    LightExcluded s 24 669693036102456459 x y z := applyCheck pass164 mark
#print axioms donor164
end C24Far
