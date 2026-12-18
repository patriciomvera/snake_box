import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p105_0 : List Key := [(264901284387132555, 0, 12, 38), (264901284387132555, 0, 38, 12), (264901284387132555, 12, 0, 22)]
theorem checked105_0 : p105_0.all (fun (_,x,y,z) => !possible 264901284387132555 x y z) = true := by decide +kernel
def p105_1 : List Key := [(264901284387132555, 12, 22, 0), (264901284387132555, 22, 12, 38), (264901284387132555, 22, 38, 12)]
theorem checked105_1 : p105_1.all (fun (_,x,y,z) => !possible 264901284387132555 x y z) = true := by decide +kernel
def p105_2 : List Key := [(264901284387132555, 38, 0, 22), (264901284387132555, 38, 22, 0)]
theorem checked105_2 : p105_2.all (fun (_,x,y,z) => !possible 264901284387132555 x y z) = true := by decide +kernel
theorem pass105 : accepted 264901284387132555 264883348603700363 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 264901284387132555 264883348603700363 = p105_0 ++ p105_1 ++ p105_2 from by decide +kernel]
  simp only [List.all_append,checked105_0,checked105_1,checked105_2,Bool.and_self]
theorem donor105 {s x y z : Nat} (mark : Marked 24 s 264901284387132555 x y z) :
    LightExcluded s 24 264901284387132555 x y z := applyCheck pass105 mark
#print axioms donor105
end C24Far
