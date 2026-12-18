import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p304_0 : List Key := [(3001971669801947275, 0, 36, 48)]
theorem checked304_0 : p304_0.all (fun (_,x,y,z) => !possible 3001971669801947275 x y z) = true := by decide +kernel
def p304_1 : List Key := [(3001971669801947275, 0, 48, 36), (3001971669801947275, 36, 0, 45)]
theorem checked304_1 : p304_1.all (fun (_,x,y,z) => !possible 3001971669801947275 x y z) = true := by decide +kernel
def p304_2 : List Key := [(3001971669801947275, 36, 45, 0), (3001971669801947275, 45, 36, 48)]
theorem checked304_2 : p304_2.all (fun (_,x,y,z) => !possible 3001971669801947275 x y z) = true := by decide +kernel
def p304_3 : List Key := [(3001971669801947275, 45, 48, 36), (3001971669801947275, 48, 0, 45)]
theorem checked304_3 : p304_3.all (fun (_,x,y,z) => !possible 3001971669801947275 x y z) = true := by decide +kernel
def p304_4 : List Key := [(3001971669801947275, 48, 45, 0)]
theorem checked304_4 : p304_4.all (fun (_,x,y,z) => !possible 3001971669801947275 x y z) = true := by decide +kernel
theorem pass304 : accepted 3001971669801947275 2929626742451916939 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3001971669801947275 2929626742451916939 = p304_0 ++ p304_1 ++ p304_2 ++ p304_3 ++ p304_4 from by decide +kernel]
  simp only [List.all_append,checked304_0,checked304_1,checked304_2,checked304_3,checked304_4,Bool.and_self]
theorem donor304 {s x y z : Nat} (mark : Marked 24 s 3001971669801947275 x y z) :
    LightExcluded s 24 3001971669801947275 x y z := applyCheck pass304 mark
#print axioms donor304
end C24Far
