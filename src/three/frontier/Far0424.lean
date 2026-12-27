import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p424_0 : List Key := [(5306730680742621323, 0, 55, 62), (5306730680742621323, 0, 62, 55)]
theorem checked424_0 : p424_0.all (fun (_,x,y,z) => !possible 5306730680742621323 x y z) = true := by decide +kernel
def p424_1 : List Key := [(5306730680742621323, 27, 55, 62)]
theorem checked424_1 : p424_1.all (fun (_,x,y,z) => !possible 5306730680742621323 x y z) = true := by decide +kernel
def p424_2 : List Key := [(5306730680742621323, 27, 62, 55), (5306730680742621323, 55, 0, 27), (5306730680742621323, 55, 27, 0)]
theorem checked424_2 : p424_2.all (fun (_,x,y,z) => !possible 5306730680742621323 x y z) = true := by decide +kernel
def p424_3 : List Key := [(5306730680742621323, 62, 0, 27), (5306730680742621323, 62, 27, 0)]
theorem checked424_3 : p424_3.all (fun (_,x,y,z) => !possible 5306730680742621323 x y z) = true := by decide +kernel
theorem pass424 : accepted 5306730680742621323 649937816261013643 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5306730680742621323 649937816261013643 = p424_0 ++ p424_1 ++ p424_2 ++ p424_3 from by decide +kernel]
  simp only [List.all_append,checked424_0,checked424_1,checked424_2,checked424_3,Bool.and_self]
theorem donor424 {s x y z : Nat} (mark : Marked 24 s 5306730680742621323 x y z) :
    LightExcluded s 24 5306730680742621323 x y z := applyCheck pass424 mark
#print axioms donor424
end C24Far
