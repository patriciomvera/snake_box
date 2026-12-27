import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p255_0 : List Key := [(1831288723514639499, 0, 25, 37), (1831288723514639499, 0, 37, 25), (1831288723514639499, 25, 0, 34)]
theorem checked255_0 : p255_0.all (fun (_,x,y,z) => !possible 1831288723514639499 x y z) = true := by decide +kernel
def p255_1 : List Key := [(1831288723514639499, 25, 34, 0), (1831288723514639499, 34, 25, 37), (1831288723514639499, 34, 37, 25)]
theorem checked255_1 : p255_1.all (fun (_,x,y,z) => !possible 1831288723514639499 x y z) = true := by decide +kernel
def p255_2 : List Key := [(1831288723514639499, 37, 0, 34)]
theorem checked255_2 : p255_2.all (fun (_,x,y,z) => !possible 1831288723514639499 x y z) = true := by decide +kernel
def p255_3 : List Key := [(1831288723514639499, 37, 34, 0)]
theorem checked255_3 : p255_3.all (fun (_,x,y,z) => !possible 1831288723514639499 x y z) = true := by decide +kernel
theorem pass255 : accepted 1831288723514639499 18014690638873739 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1831288723514639499 18014690638873739 = p255_0 ++ p255_1 ++ p255_2 ++ p255_3 from by decide +kernel]
  simp only [List.all_append,checked255_0,checked255_1,checked255_2,checked255_3,Bool.and_self]
theorem donor255 {s x y z : Nat} (mark : Marked 24 s 1831288723514639499 x y z) :
    LightExcluded s 24 1831288723514639499 x y z := applyCheck pass255 mark
#print axioms donor255
end C24Far
