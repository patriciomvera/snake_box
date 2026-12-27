import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p369_0 : List Key := [(5199207239688433803, 0, 22, 62), (5199207239688433803, 0, 62, 22)]
theorem checked369_0 : p369_0.all (fun (_,x,y,z) => !possible 5199207239688433803 x y z) = true := by decide +kernel
def p369_1 : List Key := [(5199207239688433803, 22, 0, 40), (5199207239688433803, 22, 40, 0)]
theorem checked369_1 : p369_1.all (fun (_,x,y,z) => !possible 5199207239688433803 x y z) = true := by decide +kernel
def p369_2 : List Key := [(5199207239688433803, 40, 22, 62), (5199207239688433803, 40, 62, 22)]
theorem checked369_2 : p369_2.all (fun (_,x,y,z) => !possible 5199207239688433803 x y z) = true := by decide +kernel
def p369_3 : List Key := [(5199207239688433803, 62, 0, 40), (5199207239688433803, 62, 40, 0)]
theorem checked369_3 : p369_3.all (fun (_,x,y,z) => !possible 5199207239688433803 x y z) = true := by decide +kernel
theorem pass369 : accepted 5199207239688433803 576472847384359051 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5199207239688433803 576472847384359051 = p369_0 ++ p369_1 ++ p369_2 ++ p369_3 from by decide +kernel]
  simp only [List.all_append,checked369_0,checked369_1,checked369_2,checked369_3,Bool.and_self]
theorem donor369 {s x y z : Nat} (mark : Marked 24 s 5199207239688433803 x y z) :
    LightExcluded s 24 5199207239688433803 x y z := applyCheck pass369 mark
#print axioms donor369
end C24Far
