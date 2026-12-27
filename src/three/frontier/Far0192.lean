import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p192_0 : List Key := [(1237960158111375499, 0, 41, 56), (1237960158111375499, 0, 56, 41), (1237960158111375499, 20, 41, 56)]
theorem checked192_0 : p192_0.all (fun (_,x,y,z) => !possible 1237960158111375499 x y z) = true := by decide +kernel
def p192_1 : List Key := [(1237960158111375499, 20, 56, 41), (1237960158111375499, 41, 0, 20), (1237960158111375499, 41, 20, 0)]
theorem checked192_1 : p192_1.all (fun (_,x,y,z) => !possible 1237960158111375499 x y z) = true := by decide +kernel
def p192_2 : List Key := [(1237960158111375499, 56, 0, 20), (1237960158111375499, 56, 20, 0)]
theorem checked192_2 : p192_2.all (fun (_,x,y,z) => !possible 1237960158111375499 x y z) = true := by decide +kernel
theorem pass192 : accepted 1237960158111375499 1850777739 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1237960158111375499 1850777739 = p192_0 ++ p192_1 ++ p192_2 from by decide +kernel]
  simp only [List.all_append,checked192_0,checked192_1,checked192_2,Bool.and_self]
theorem donor192 {s x y z : Nat} (mark : Marked 24 s 1237960158111375499 x y z) :
    LightExcluded s 24 1237960158111375499 x y z := applyCheck pass192 mark
#print axioms donor192
end C24Far
