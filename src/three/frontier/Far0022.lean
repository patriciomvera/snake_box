import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p22_0 : List Key := [(111221597969368203, 0, 34, 55), (111221597969368203, 0, 55, 34)]
theorem checked22_0 : p22_0.all (fun (_,x,y,z) => !possible 111221597969368203 x y z) = true := by decide +kernel
def p22_1 : List Key := [(111221597969368203, 22, 34, 55)]
theorem checked22_1 : p22_1.all (fun (_,x,y,z) => !possible 111221597969368203 x y z) = true := by decide +kernel
def p22_2 : List Key := [(111221597969368203, 22, 55, 34), (111221597969368203, 34, 0, 22)]
theorem checked22_2 : p22_2.all (fun (_,x,y,z) => !possible 111221597969368203 x y z) = true := by decide +kernel
def p22_3 : List Key := [(111221597969368203, 34, 22, 0), (111221597969368203, 55, 0, 22), (111221597969368203, 55, 22, 0)]
theorem checked22_3 : p22_3.all (fun (_,x,y,z) => !possible 111221597969368203 x y z) = true := by decide +kernel
theorem pass22 : accepted 111221597969368203 1045480587 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 111221597969368203 1045480587 = p22_0 ++ p22_1 ++ p22_2 ++ p22_3 from by decide +kernel]
  simp only [List.all_append,checked22_0,checked22_1,checked22_2,checked22_3,Bool.and_self]
theorem donor22 {s x y z : Nat} (mark : Marked 24 s 111221597969368203 x y z) :
    LightExcluded s 24 111221597969368203 x y z := applyCheck pass22 mark
#print axioms donor22
end C24Far
