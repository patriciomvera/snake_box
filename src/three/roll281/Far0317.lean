import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p317_0 : List Key := [(4110110203384743051, 0, 34, 37), (4110110203384743051, 0, 37, 34), (4110110203384743051, 34, 0, 49)]
theorem checked317_0 : p317_0.all (fun (_,x,y,z) => !possible 4110110203384743051 x y z) = true := by decide +kernel
def p317_1 : List Key := [(4110110203384743051, 34, 49, 0), (4110110203384743051, 37, 0, 49)]
theorem checked317_1 : p317_1.all (fun (_,x,y,z) => !possible 4110110203384743051 x y z) = true := by decide +kernel
def p317_2 : List Key := [(4110110203384743051, 37, 49, 0), (4110110203384743051, 49, 34, 37), (4110110203384743051, 49, 37, 34)]
theorem checked317_2 : p317_2.all (fun (_,x,y,z) => !possible 4110110203384743051 x y z) = true := by decide +kernel
theorem pass317 : accepted 4110110203384743051 4110109705168536715 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4110110203384743051 4110109705168536715 = p317_0 ++ p317_1 ++ p317_2 from by decide +kernel]
  simp only [List.all_append,checked317_0,checked317_1,checked317_2,Bool.and_self]
theorem donor317 {s x y z : Nat} (mark : Marked 24 s 4110110203384743051 x y z) :
    LightExcluded s 24 4110110203384743051 x y z := applyCheck pass317 mark
#print axioms donor317
end C24Far
