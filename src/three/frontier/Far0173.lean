import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p173_0 : List Key := [(695818736184378507, 0, 34, 56), (695818736184378507, 0, 56, 34), (695818736184378507, 25, 34, 56)]
theorem checked173_0 : p173_0.all (fun (_,x,y,z) => !possible 695818736184378507 x y z) = true := by decide +kernel
def p173_1 : List Key := [(695818736184378507, 25, 56, 34), (695818736184378507, 34, 0, 25), (695818736184378507, 34, 25, 0), (695818736184378507, 56, 0, 25)]
theorem checked173_1 : p173_1.all (fun (_,x,y,z) => !possible 695818736184378507 x y z) = true := by decide +kernel
def p173_2 : List Key := [(695818736184378507, 56, 25, 0)]
theorem checked173_2 : p173_2.all (fun (_,x,y,z) => !possible 695818736184378507 x y z) = true := by decide +kernel
theorem pass173 : accepted 695818736184378507 911525003 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 695818736184378507 911525003 = p173_0 ++ p173_1 ++ p173_2 from by decide +kernel]
  simp only [List.all_append,checked173_0,checked173_1,checked173_2,Bool.and_self]
theorem donor173 {s x y z : Nat} (mark : Marked 24 s 695818736184378507 x y z) :
    LightExcluded s 24 695818736184378507 x y z := applyCheck pass173 mark
#print axioms donor173
end C24Far
