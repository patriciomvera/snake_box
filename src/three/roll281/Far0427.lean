import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p427_0 : List Key := [(5306730682118086795, 0, 20, 55), (5306730682118086795, 0, 55, 20)]
theorem checked427_0 : p427_0.all (fun (_,x,y,z) => !possible 5306730682118086795 x y z) = true := by decide +kernel
def p427_1 : List Key := [(5306730682118086795, 20, 0, 50)]
theorem checked427_1 : p427_1.all (fun (_,x,y,z) => !possible 5306730682118086795 x y z) = true := by decide +kernel
def p427_2 : List Key := [(5306730682118086795, 20, 50, 0), (5306730682118086795, 50, 20, 55)]
theorem checked427_2 : p427_2.all (fun (_,x,y,z) => !possible 5306730682118086795 x y z) = true := by decide +kernel
def p427_3 : List Key := [(5306730682118086795, 50, 55, 20), (5306730682118086795, 55, 0, 50)]
theorem checked427_3 : p427_3.all (fun (_,x,y,z) => !possible 5306730682118086795 x y z) = true := by decide +kernel
def p427_4 : List Key := [(5306730682118086795, 55, 50, 0)]
theorem checked427_4 : p427_4.all (fun (_,x,y,z) => !possible 5306730682118086795 x y z) = true := by decide +kernel
theorem pass427 : accepted 5306730682118086795 649937816557494411 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5306730682118086795 649937816557494411 = p427_0 ++ p427_1 ++ p427_2 ++ p427_3 ++ p427_4 from by decide +kernel]
  simp only [List.all_append,checked427_0,checked427_1,checked427_2,checked427_3,checked427_4,Bool.and_self]
theorem donor427 {s x y z : Nat} (mark : Marked 24 s 5306730682118086795 x y z) :
    LightExcluded s 24 5306730682118086795 x y z := applyCheck pass427 mark
#print axioms donor427
end C24Far
