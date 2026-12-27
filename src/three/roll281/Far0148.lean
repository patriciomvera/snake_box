import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p148_0 : List Key := [(651653552853533835, 0, 34, 59), (651653552853533835, 0, 59, 34), (651653552853533835, 25, 34, 59), (651653552853533835, 25, 59, 34)]
theorem checked148_0 : p148_0.all (fun (_,x,y,z) => !possible 651653552853533835 x y z) = true := by decide +kernel
def p148_1 : List Key := [(651653552853533835, 34, 0, 25), (651653552853533835, 34, 25, 0), (651653552853533835, 59, 0, 25), (651653552853533835, 59, 25, 0)]
theorem checked148_1 : p148_1.all (fun (_,x,y,z) => !possible 651653552853533835 x y z) = true := by decide +kernel
theorem pass148 : accepted 651653552853533835 645186699 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 651653552853533835 645186699 = p148_0 ++ p148_1 from by decide +kernel]
  simp only [List.all_append,checked148_0,checked148_1,Bool.and_self]
theorem donor148 {s x y z : Nat} (mark : Marked 24 s 651653552853533835 x y z) :
    LightExcluded s 24 651653552853533835 x y z := applyCheck pass148 mark
#print axioms donor148
end C24Far
