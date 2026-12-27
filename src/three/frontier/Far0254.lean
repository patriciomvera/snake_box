import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p254_0 : List Key := [(1831041333366932619, 0, 48, 51), (1831041333366932619, 0, 51, 48)]
theorem checked254_0 : p254_0.all (fun (_,x,y,z) => !possible 1831041333366932619 x y z) = true := by decide +kernel
def p254_1 : List Key := [(1831041333366932619, 34, 48, 51)]
theorem checked254_1 : p254_1.all (fun (_,x,y,z) => !possible 1831041333366932619 x y z) = true := by decide +kernel
def p254_2 : List Key := [(1831041333366932619, 34, 51, 48)]
theorem checked254_2 : p254_2.all (fun (_,x,y,z) => !possible 1831041333366932619 x y z) = true := by decide +kernel
def p254_3 : List Key := [(1831041333366932619, 48, 0, 34)]
theorem checked254_3 : p254_3.all (fun (_,x,y,z) => !possible 1831041333366932619 x y z) = true := by decide +kernel
def p254_4 : List Key := [(1831041333366932619, 48, 34, 0)]
theorem checked254_4 : p254_4.all (fun (_,x,y,z) => !possible 1831041333366932619 x y z) = true := by decide +kernel
def p254_5 : List Key := [(1831041333366932619, 51, 0, 34)]
theorem checked254_5 : p254_5.all (fun (_,x,y,z) => !possible 1831041333366932619 x y z) = true := by decide +kernel
def p254_6 : List Key := [(1831041333366932619, 51, 34, 0)]
theorem checked254_6 : p254_6.all (fun (_,x,y,z) => !possible 1831041333366932619 x y z) = true := by decide +kernel
theorem pass254 : accepted 1831041333366932619 18014690638873739 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1831041333366932619 18014690638873739 = p254_0 ++ p254_1 ++ p254_2 ++ p254_3 ++ p254_4 ++ p254_5 ++ p254_6 from by decide +kernel]
  simp only [List.all_append,checked254_0,checked254_1,checked254_2,checked254_3,checked254_4,checked254_5,checked254_6,Bool.and_self]
theorem donor254 {s x y z : Nat} (mark : Marked 24 s 1831041333366932619 x y z) :
    LightExcluded s 24 1831041333366932619 x y z := applyCheck pass254 mark
#print axioms donor254
end C24Far
