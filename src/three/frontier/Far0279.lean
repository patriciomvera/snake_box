import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p279_0 : List Key := [(2569616212117196939, 0, 48, 51)]
theorem checked279_0 : p279_0.all (fun (_,x,y,z) => !possible 2569616212117196939 x y z) = true := by decide +kernel
def p279_1 : List Key := [(2569616212117196939, 0, 51, 48)]
theorem checked279_1 : p279_1.all (fun (_,x,y,z) => !possible 2569616212117196939 x y z) = true := by decide +kernel
def p279_2 : List Key := [(2569616212117196939, 43, 48, 51)]
theorem checked279_2 : p279_2.all (fun (_,x,y,z) => !possible 2569616212117196939 x y z) = true := by decide +kernel
def p279_3 : List Key := [(2569616212117196939, 43, 51, 48)]
theorem checked279_3 : p279_3.all (fun (_,x,y,z) => !possible 2569616212117196939 x y z) = true := by decide +kernel
def p279_4 : List Key := [(2569616212117196939, 48, 0, 43), (2569616212117196939, 48, 43, 0)]
theorem checked279_4 : p279_4.all (fun (_,x,y,z) => !possible 2569616212117196939 x y z) = true := by decide +kernel
def p279_5 : List Key := [(2569616212117196939, 51, 0, 43), (2569616212117196939, 51, 43, 0)]
theorem checked279_5 : p279_5.all (fun (_,x,y,z) => !possible 2569616212117196939 x y z) = true := by decide +kernel
theorem pass279 : accepted 2569616212117196939 31149725618315 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2569616212117196939 31149725618315 = p279_0 ++ p279_1 ++ p279_2 ++ p279_3 ++ p279_4 ++ p279_5 from by decide +kernel]
  simp only [List.all_append,checked279_0,checked279_1,checked279_2,checked279_3,checked279_4,checked279_5,Bool.and_self]
theorem donor279 {s x y z : Nat} (mark : Marked 24 s 2569616212117196939 x y z) :
    LightExcluded s 24 2569616212117196939 x y z := applyCheck pass279 mark
#print axioms donor279
end C24Far
