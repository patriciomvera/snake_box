import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p396_0 : List Key := [(5272109258540102795, 0, 56, 62), (5272109258540102795, 0, 62, 56)]
theorem checked396_0 : p396_0.all (fun (_,x,y,z) => !possible 5272109258540102795 x y z) = true := by decide +kernel
def p396_1 : List Key := [(5272109258540102795, 10, 56, 62), (5272109258540102795, 10, 62, 56)]
theorem checked396_1 : p396_1.all (fun (_,x,y,z) => !possible 5272109258540102795 x y z) = true := by decide +kernel
def p396_2 : List Key := [(5272109258540102795, 56, 0, 10), (5272109258540102795, 56, 10, 0)]
theorem checked396_2 : p396_2.all (fun (_,x,y,z) => !possible 5272109258540102795 x y z) = true := by decide +kernel
def p396_3 : List Key := [(5272109258540102795, 62, 0, 10), (5272109258540102795, 62, 10, 0)]
theorem checked396_3 : p396_3.all (fun (_,x,y,z) => !possible 5272109258540102795 x y z) = true := by decide +kernel
theorem pass396 : accepted 5272109258540102795 341095563 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5272109258540102795 341095563 = p396_0 ++ p396_1 ++ p396_2 ++ p396_3 from by decide +kernel]
  simp only [List.all_append,checked396_0,checked396_1,checked396_2,checked396_3,Bool.and_self]
theorem donor396 {s x y z : Nat} (mark : Marked 24 s 5272109258540102795 x y z) :
    LightExcluded s 24 5272109258540102795 x y z := applyCheck pass396 mark
#print axioms donor396
end C24Far
