import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p300_0 : List Key := [(3001943082902275211, 0, 34, 36), (3001943082902275211, 0, 36, 34)]
theorem checked300_0 : p300_0.all (fun (_,x,y,z) => !possible 3001943082902275211 x y z) = true := by decide +kernel
def p300_1 : List Key := [(3001943082902275211, 34, 0, 48)]
theorem checked300_1 : p300_1.all (fun (_,x,y,z) => !possible 3001943082902275211 x y z) = true := by decide +kernel
def p300_2 : List Key := [(3001943082902275211, 34, 48, 0)]
theorem checked300_2 : p300_2.all (fun (_,x,y,z) => !possible 3001943082902275211 x y z) = true := by decide +kernel
def p300_3 : List Key := [(3001943082902275211, 36, 0, 48), (3001943082902275211, 36, 48, 0)]
theorem checked300_3 : p300_3.all (fun (_,x,y,z) => !possible 3001943082902275211 x y z) = true := by decide +kernel
def p300_4 : List Key := [(3001943082902275211, 48, 34, 36)]
theorem checked300_4 : p300_4.all (fun (_,x,y,z) => !possible 3001943082902275211 x y z) = true := by decide +kernel
def p300_5 : List Key := [(3001943082902275211, 48, 36, 34)]
theorem checked300_5 : p300_5.all (fun (_,x,y,z) => !possible 3001943082902275211 x y z) = true := by decide +kernel
theorem pass300 : accepted 3001943082902275211 3001942722125022347 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3001943082902275211 3001942722125022347 = p300_0 ++ p300_1 ++ p300_2 ++ p300_3 ++ p300_4 ++ p300_5 from by decide +kernel]
  simp only [List.all_append,checked300_0,checked300_1,checked300_2,checked300_3,checked300_4,checked300_5,Bool.and_self]
theorem donor300 {s x y z : Nat} (mark : Marked 24 s 3001943082902275211 x y z) :
    LightExcluded s 24 3001943082902275211 x y z := applyCheck pass300 mark
#print axioms donor300
end C24Far
