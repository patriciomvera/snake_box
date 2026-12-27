import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p75_0 : List Key := [(255946998592610443, 0, 37, 55), (255946998592610443, 0, 55, 37), (255946998592610443, 27, 37, 55)]
theorem checked75_0 : p75_0.all (fun (_,x,y,z) => !possible 255946998592610443 x y z) = true := by decide +kernel
def p75_1 : List Key := [(255946998592610443, 27, 55, 37), (255946998592610443, 37, 0, 27), (255946998592610443, 37, 27, 0), (255946998592610443, 55, 0, 27), (255946998592610443, 55, 27, 0)]
theorem checked75_1 : p75_1.all (fun (_,x,y,z) => !possible 255946998592610443 x y z) = true := by decide +kernel
theorem pass75 : accepted 255946998592610443 1819320459 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 255946998592610443 1819320459 = p75_0 ++ p75_1 from by decide +kernel]
  simp only [List.all_append,checked75_0,checked75_1,Bool.and_self]
theorem donor75 {s x y z : Nat} (mark : Marked 24 s 255946998592610443 x y z) :
    LightExcluded s 24 255946998592610443 x y z := applyCheck pass75 mark
#print axioms donor75
end C24Far
