import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p318_0 : List Key := [(4110390578849825931, 0, 34, 37), (4110390578849825931, 0, 37, 34), (4110390578849825931, 34, 0, 41)]
theorem checked318_0 : p318_0.all (fun (_,x,y,z) => !possible 4110390578849825931 x y z) = true := by decide +kernel
def p318_1 : List Key := [(4110390578849825931, 34, 41, 0), (4110390578849825931, 37, 0, 41)]
theorem checked318_1 : p318_1.all (fun (_,x,y,z) => !possible 4110390578849825931 x y z) = true := by decide +kernel
def p318_2 : List Key := [(4110390578849825931, 37, 41, 0), (4110390578849825931, 41, 34, 37), (4110390578849825931, 41, 37, 34)]
theorem checked318_2 : p318_2.all (fun (_,x,y,z) => !possible 4110390578849825931 x y z) = true := by decide +kernel
theorem pass318 : accepted 4110390578849825931 4110390080633619595 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4110390578849825931 4110390080633619595 = p318_0 ++ p318_1 ++ p318_2 from by decide +kernel]
  simp only [List.all_append,checked318_0,checked318_1,checked318_2,Bool.and_self]
theorem donor318 {s x y z : Nat} (mark : Marked 24 s 4110390578849825931 x y z) :
    LightExcluded s 24 4110390578849825931 x y z := applyCheck pass318 mark
#print axioms donor318
end C24Far
