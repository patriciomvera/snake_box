import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p426_0 : List Key := [(5306730681279488139, 0, 55, 62)]
theorem checked426_0 : p426_0.all (fun (_,x,y,z) => !possible 5306730681279488139 x y z) = true := by decide +kernel
def p426_1 : List Key := [(5306730681279488139, 0, 62, 55)]
theorem checked426_1 : p426_1.all (fun (_,x,y,z) => !possible 5306730681279488139 x y z) = true := by decide +kernel
def p426_2 : List Key := [(5306730681279488139, 27, 55, 62)]
theorem checked426_2 : p426_2.all (fun (_,x,y,z) => !possible 5306730681279488139 x y z) = true := by decide +kernel
def p426_3 : List Key := [(5306730681279488139, 27, 62, 55), (5306730681279488139, 55, 0, 27), (5306730681279488139, 55, 27, 0)]
theorem checked426_3 : p426_3.all (fun (_,x,y,z) => !possible 5306730681279488139 x y z) = true := by decide +kernel
def p426_4 : List Key := [(5306730681279488139, 62, 0, 27), (5306730681279488139, 62, 27, 0)]
theorem checked426_4 : p426_4.all (fun (_,x,y,z) => !possible 5306730681279488139 x y z) = true := by decide +kernel
theorem pass426 : accepted 5306730681279488139 649937816797880459 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5306730681279488139 649937816797880459 = p426_0 ++ p426_1 ++ p426_2 ++ p426_3 ++ p426_4 from by decide +kernel]
  simp only [List.all_append,checked426_0,checked426_1,checked426_2,checked426_3,checked426_4,Bool.and_self]
theorem donor426 {s x y z : Nat} (mark : Marked 24 s 5306730681279488139 x y z) :
    LightExcluded s 24 5306730681279488139 x y z := applyCheck pass426 mark
#print axioms donor426
end C24Far
