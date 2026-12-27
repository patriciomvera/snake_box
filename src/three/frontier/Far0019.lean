import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p19_0 : List Key := [(111221597703029899, 0, 34, 55), (111221597703029899, 0, 55, 34), (111221597703029899, 22, 34, 55)]
theorem checked19_0 : p19_0.all (fun (_,x,y,z) => !possible 111221597703029899 x y z) = true := by decide +kernel
def p19_1 : List Key := [(111221597703029899, 22, 55, 34), (111221597703029899, 34, 0, 22), (111221597703029899, 34, 22, 0)]
theorem checked19_1 : p19_1.all (fun (_,x,y,z) => !possible 111221597703029899 x y z) = true := by decide +kernel
def p19_2 : List Key := [(111221597703029899, 55, 0, 22), (111221597703029899, 55, 22, 0)]
theorem checked19_2 : p19_2.all (fun (_,x,y,z) => !possible 111221597703029899 x y z) = true := by decide +kernel
theorem pass19 : accepted 111221597703029899 779142283 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 111221597703029899 779142283 = p19_0 ++ p19_1 ++ p19_2 from by decide +kernel]
  simp only [List.all_append,checked19_0,checked19_1,checked19_2,Bool.and_self]
theorem donor19 {s x y z : Nat} (mark : Marked 24 s 111221597703029899 x y z) :
    LightExcluded s 24 111221597703029899 x y z := applyCheck pass19 mark
#print axioms donor19
end C24Far
