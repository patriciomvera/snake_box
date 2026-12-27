import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p333_0 : List Key := [(4741073386728607947, 0, 37, 62), (4741073386728607947, 0, 62, 37), (4741073386728607947, 18, 37, 62), (4741073386728607947, 18, 62, 37)]
theorem checked333_0 : p333_0.all (fun (_,x,y,z) => !possible 4741073386728607947 x y z) = true := by decide +kernel
def p333_1 : List Key := [(4741073386728607947, 37, 0, 18)]
theorem checked333_1 : p333_1.all (fun (_,x,y,z) => !possible 4741073386728607947 x y z) = true := by decide +kernel
def p333_2 : List Key := [(4741073386728607947, 37, 18, 0)]
theorem checked333_2 : p333_2.all (fun (_,x,y,z) => !possible 4741073386728607947 x y z) = true := by decide +kernel
def p333_3 : List Key := [(4741073386728607947, 62, 0, 18)]
theorem checked333_3 : p333_3.all (fun (_,x,y,z) => !possible 4741073386728607947 x y z) = true := by decide +kernel
def p333_4 : List Key := [(4741073386728607947, 62, 18, 0)]
theorem checked333_4 : p333_4.all (fun (_,x,y,z) => !possible 4741073386728607947 x y z) = true := by decide +kernel
theorem pass333 : accepted 4741073386728607947 1040470219 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4741073386728607947 1040470219 = p333_0 ++ p333_1 ++ p333_2 ++ p333_3 ++ p333_4 from by decide +kernel]
  simp only [List.all_append,checked333_0,checked333_1,checked333_2,checked333_3,checked333_4,Bool.and_self]
theorem donor333 {s x y z : Nat} (mark : Marked 24 s 4741073386728607947 x y z) :
    LightExcluded s 24 4741073386728607947 x y z := applyCheck pass333 mark
#print axioms donor333
end C24Far
