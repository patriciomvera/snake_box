import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p268_0 : List Key := [(2417066807783624843, 0, 55, 61), (2417066807783624843, 0, 61, 55)]
theorem checked268_0 : p268_0.all (fun (_,x,y,z) => !possible 2417066807783624843 x y z) = true := by decide +kernel
def p268_1 : List Key := [(2417066807783624843, 12, 55, 61), (2417066807783624843, 12, 61, 55), (2417066807783624843, 55, 0, 12)]
theorem checked268_1 : p268_1.all (fun (_,x,y,z) => !possible 2417066807783624843 x y z) = true := by decide +kernel
def p268_2 : List Key := [(2417066807783624843, 55, 12, 0), (2417066807783624843, 61, 0, 12)]
theorem checked268_2 : p268_2.all (fun (_,x,y,z) => !possible 2417066807783624843 x y z) = true := by decide +kernel
def p268_3 : List Key := [(2417066807783624843, 61, 12, 0)]
theorem checked268_3 : p268_3.all (fun (_,x,y,z) => !possible 2417066807783624843 x y z) = true := by decide +kernel
theorem pass268 : accepted 2417066807783624843 2622787723 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2417066807783624843 2622787723 = p268_0 ++ p268_1 ++ p268_2 ++ p268_3 from by decide +kernel]
  simp only [List.all_append,checked268_0,checked268_1,checked268_2,checked268_3,Bool.and_self]
theorem donor268 {s x y z : Nat} (mark : Marked 24 s 2417066807783624843 x y z) :
    LightExcluded s 24 2417066807783624843 x y z := applyCheck pass268 mark
#print axioms donor268
end C24Far
