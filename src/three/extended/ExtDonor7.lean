import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p7_0 : List Key := [(13882094425029526667, 0, 43, 62), (13882094425029526667, 0, 62, 43), (13882094425029526667, 22, 43, 62)]
theorem checked7_0 : p7_0.all (fun (_,x,y,z) => !possible 13882094425029526667 x y z) = true := by decide +kernel
def p7_1 : List Key := [(13882094425029526667, 22, 62, 43), (13882094425029526667, 43, 0, 22), (13882094425029526667, 43, 22, 0)]
theorem checked7_1 : p7_1.all (fun (_,x,y,z) => !possible 13882094425029526667 x y z) = true := by decide +kernel
def p7_2 : List Key := [(13882094425029526667, 62, 0, 22), (13882094425029526667, 62, 22, 0)]
theorem checked7_2 : p7_2.all (fun (_,x,y,z) => !possible 13882094425029526667 x y z) = true := by decide +kernel
theorem pass7 : accepted 13882094425029526667 1045480587 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 13882094425029526667 1045480587 = p7_0 ++ p7_1 ++ p7_2 from by decide +kernel]
  simp only [List.all_append,checked7_0,checked7_1,checked7_2,Bool.and_self]
theorem donor7 {s x y z : Nat} (mark : Marked 26 s 13882094425029526667 x y z) :
    LightExcluded 0 22 13882094425029526667 x y z := applyCheck pass7 mark
#print axioms donor7
end Q7Extend
