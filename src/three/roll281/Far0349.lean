import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p349_0 : List Key := [(4856196653783470283, 0, 31, 62), (4856196653783470283, 0, 62, 31), (4856196653783470283, 31, 0, 57)]
theorem checked349_0 : p349_0.all (fun (_,x,y,z) => !possible 4856196653783470283 x y z) = true := by decide +kernel
def p349_1 : List Key := [(4856196653783470283, 31, 57, 0), (4856196653783470283, 57, 31, 62)]
theorem checked349_1 : p349_1.all (fun (_,x,y,z) => !possible 4856196653783470283 x y z) = true := by decide +kernel
def p349_2 : List Key := [(4856196653783470283, 57, 62, 31), (4856196653783470283, 62, 0, 57), (4856196653783470283, 62, 57, 0)]
theorem checked349_2 : p349_2.all (fun (_,x,y,z) => !possible 4856196653783470283 x y z) = true := by decide +kernel
theorem pass349 : accepted 4856196653783470283 225370334590685387 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4856196653783470283 225370334590685387 = p349_0 ++ p349_1 ++ p349_2 from by decide +kernel]
  simp only [List.all_append,checked349_0,checked349_1,checked349_2,Bool.and_self]
theorem donor349 {s x y z : Nat} (mark : Marked 24 s 4856196653783470283 x y z) :
    LightExcluded s 24 4856196653783470283 x y z := applyCheck pass349 mark
#print axioms donor349
end C24Far
