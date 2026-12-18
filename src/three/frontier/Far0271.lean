import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p271_0 : List Key := [(2435081189110879371, 0, 12, 21), (2435081189110879371, 0, 21, 12)]
theorem checked271_0 : p271_0.all (fun (_,x,y,z) => !possible 2435081189110879371 x y z) = true := by decide +kernel
def p271_1 : List Key := [(2435081189110879371, 12, 0, 61), (2435081189110879371, 12, 61, 0)]
theorem checked271_1 : p271_1.all (fun (_,x,y,z) => !possible 2435081189110879371 x y z) = true := by decide +kernel
def p271_2 : List Key := [(2435081189110879371, 21, 0, 61), (2435081189110879371, 21, 61, 0)]
theorem checked271_2 : p271_2.all (fun (_,x,y,z) => !possible 2435081189110879371 x y z) = true := by decide +kernel
def p271_3 : List Key := [(2435081189110879371, 61, 12, 21), (2435081189110879371, 61, 21, 12)]
theorem checked271_3 : p271_3.all (fun (_,x,y,z) => !possible 2435081189110879371 x y z) = true := by decide +kernel
theorem pass271 : accepted 2435081189110879371 2435081188839294091 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2435081189110879371 2435081188839294091 = p271_0 ++ p271_1 ++ p271_2 ++ p271_3 from by decide +kernel]
  simp only [List.all_append,checked271_0,checked271_1,checked271_2,checked271_3,Bool.and_self]
theorem donor271 {s x y z : Nat} (mark : Marked 24 s 2435081189110879371 x y z) :
    LightExcluded s 24 2435081189110879371 x y z := applyCheck pass271 mark
#print axioms donor271
end C24Far
