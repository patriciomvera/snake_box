import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p76_0 : List Key := [(255964315900747915, 0, 37, 55), (255964315900747915, 0, 55, 37), (255964315900747915, 27, 37, 55)]
theorem checked76_0 : p76_0.all (fun (_,x,y,z) => !possible 255964315900747915 x y z) = true := by decide +kernel
def p76_1 : List Key := [(255964315900747915, 27, 55, 37), (255964315900747915, 37, 0, 27), (255964315900747915, 37, 27, 0), (255964315900747915, 55, 0, 27)]
theorem checked76_1 : p76_1.all (fun (_,x,y,z) => !possible 255964315900747915 x y z) = true := by decide +kernel
def p76_2 : List Key := [(255964315900747915, 55, 27, 0)]
theorem checked76_2 : p76_2.all (fun (_,x,y,z) => !possible 255964315900747915 x y z) = true := by decide +kernel
theorem pass76 : accepted 255964315900747915 1819320459 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 255964315900747915 1819320459 = p76_0 ++ p76_1 ++ p76_2 from by decide +kernel]
  simp only [List.all_append,checked76_0,checked76_1,checked76_2,Bool.and_self]
theorem donor76 {s x y z : Nat} (mark : Marked 24 s 255964315900747915 x y z) :
    LightExcluded s 24 255964315900747915 x y z := applyCheck pass76 mark
#print axioms donor76
end C24Far
