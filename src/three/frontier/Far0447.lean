import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p447_0 : List Key := [(5840726921523265675, 0, 21, 49), (5840726921523265675, 0, 49, 21)]
theorem checked447_0 : p447_0.all (fun (_,x,y,z) => !possible 5840726921523265675 x y z) = true := by decide +kernel
def p447_1 : List Key := [(5840726921523265675, 21, 0, 36), (5840726921523265675, 21, 36, 0)]
theorem checked447_1 : p447_1.all (fun (_,x,y,z) => !possible 5840726921523265675 x y z) = true := by decide +kernel
def p447_2 : List Key := [(5840726921523265675, 36, 21, 49)]
theorem checked447_2 : p447_2.all (fun (_,x,y,z) => !possible 5840726921523265675 x y z) = true := by decide +kernel
def p447_3 : List Key := [(5840726921523265675, 36, 49, 21), (5840726921523265675, 49, 0, 36)]
theorem checked447_3 : p447_3.all (fun (_,x,y,z) => !possible 5840726921523265675 x y z) = true := by decide +kernel
def p447_4 : List Key := [(5840726921523265675, 49, 36, 0)]
theorem checked447_4 : p447_4.all (fun (_,x,y,z) => !possible 5840726921523265675 x y z) = true := by decide +kernel
theorem pass447 : accepted 5840726921523265675 5836786271841714315 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5840726921523265675 5836786271841714315 = p447_0 ++ p447_1 ++ p447_2 ++ p447_3 ++ p447_4 from by decide +kernel]
  simp only [List.all_append,checked447_0,checked447_1,checked447_2,checked447_3,checked447_4,Bool.and_self]
theorem donor447 {s x y z : Nat} (mark : Marked 24 s 5840726921523265675 x y z) :
    LightExcluded s 24 5840726921523265675 x y z := applyCheck pass447 mark
#print axioms donor447
end C24Far
