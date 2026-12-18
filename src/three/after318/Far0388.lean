import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p388_0 : List Key := [(5270138936387470475, 0, 59, 62), (5270138936387470475, 0, 62, 59)]
theorem checked388_0 : p388_0.all (fun (_,x,y,z) => !possible 5270138936387470475 x y z) = true := by decide +kernel
def p388_1 : List Key := [(5270138936387470475, 10, 59, 62), (5270138936387470475, 10, 62, 59)]
theorem checked388_1 : p388_1.all (fun (_,x,y,z) => !possible 5270138936387470475 x y z) = true := by decide +kernel
def p388_2 : List Key := [(5270138936387470475, 59, 0, 10)]
theorem checked388_2 : p388_2.all (fun (_,x,y,z) => !possible 5270138936387470475 x y z) = true := by decide +kernel
def p388_3 : List Key := [(5270138936387470475, 59, 10, 0), (5270138936387470475, 62, 0, 10)]
theorem checked388_3 : p388_3.all (fun (_,x,y,z) => !possible 5270138936387470475 x y z) = true := by decide +kernel
def p388_4 : List Key := [(5270138936387470475, 62, 10, 0)]
theorem checked388_4 : p388_4.all (fun (_,x,y,z) => !possible 5270138936387470475 x y z) = true := by decide +kernel
theorem pass388 : accepted 5270138936387470475 3025437835 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5270138936387470475 3025437835 = p388_0 ++ p388_1 ++ p388_2 ++ p388_3 ++ p388_4 from by decide +kernel]
  simp only [List.all_append,checked388_0,checked388_1,checked388_2,checked388_3,checked388_4,Bool.and_self]
theorem donor388 {s x y z : Nat} (mark : Marked 24 s 5270138936387470475 x y z) :
    LightExcluded s 24 5270138936387470475 x y z := applyCheck pass388 mark
#print axioms donor388
end C24Far
