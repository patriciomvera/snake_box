import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p176_0 : List Key := [(696100211127526539, 0, 34, 48)]
theorem checked176_0 : p176_0.all (fun (_,x,y,z) => !possible 696100211127526539 x y z) = true := by decide +kernel
def p176_1 : List Key := [(696100211127526539, 0, 48, 34)]
theorem checked176_1 : p176_1.all (fun (_,x,y,z) => !possible 696100211127526539 x y z) = true := by decide +kernel
def p176_2 : List Key := [(696100211127526539, 10, 34, 48)]
theorem checked176_2 : p176_2.all (fun (_,x,y,z) => !possible 696100211127526539 x y z) = true := by decide +kernel
def p176_3 : List Key := [(696100211127526539, 10, 48, 34)]
theorem checked176_3 : p176_3.all (fun (_,x,y,z) => !possible 696100211127526539 x y z) = true := by decide +kernel
def p176_4 : List Key := [(696100211127526539, 34, 0, 10)]
theorem checked176_4 : p176_4.all (fun (_,x,y,z) => !possible 696100211127526539 x y z) = true := by decide +kernel
def p176_5 : List Key := [(696100211127526539, 34, 10, 0)]
theorem checked176_5 : p176_5.all (fun (_,x,y,z) => !possible 696100211127526539 x y z) = true := by decide +kernel
def p176_6 : List Key := [(696100211127526539, 48, 0, 10)]
theorem checked176_6 : p176_6.all (fun (_,x,y,z) => !possible 696100211127526539 x y z) = true := by decide +kernel
def p176_7 : List Key := [(696100211127526539, 48, 10, 0)]
theorem checked176_7 : p176_7.all (fun (_,x,y,z) => !possible 696100211127526539 x y z) = true := by decide +kernel
theorem pass176 : accepted 696100211127526539 877962379 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 696100211127526539 877962379 = p176_0 ++ p176_1 ++ p176_2 ++ p176_3 ++ p176_4 ++ p176_5 ++ p176_6 ++ p176_7 from by decide +kernel]
  simp only [List.all_append,checked176_0,checked176_1,checked176_2,checked176_3,checked176_4,checked176_5,checked176_6,checked176_7,Bool.and_self]
theorem donor176 {s x y z : Nat} (mark : Marked 24 s 696100211127526539 x y z) :
    LightExcluded s 24 696100211127526539 x y z := applyCheck pass176 mark
#print axioms donor176
end C24Far
