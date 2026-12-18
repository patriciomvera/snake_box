import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p160_0 : List Key := [(660352889118835851, 0, 34, 56), (660352889118835851, 0, 56, 34), (660352889118835851, 25, 34, 56)]
theorem checked160_0 : p160_0.all (fun (_,x,y,z) => !possible 660352889118835851 x y z) = true := by decide +kernel
def p160_1 : List Key := [(660352889118835851, 25, 56, 34), (660352889118835851, 34, 0, 25), (660352889118835851, 34, 25, 0), (660352889118835851, 56, 0, 25)]
theorem checked160_1 : p160_1.all (fun (_,x,y,z) => !possible 660352889118835851 x y z) = true := by decide +kernel
def p160_2 : List Key := [(660352889118835851, 56, 25, 0)]
theorem checked160_2 : p160_2.all (fun (_,x,y,z) => !possible 660352889118835851 x y z) = true := by decide +kernel
theorem pass160 : accepted 660352889118835851 911525003 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 660352889118835851 911525003 = p160_0 ++ p160_1 ++ p160_2 from by decide +kernel]
  simp only [List.all_append,checked160_0,checked160_1,checked160_2,Bool.and_self]
theorem donor160 {s x y z : Nat} (mark : Marked 24 s 660352889118835851 x y z) :
    LightExcluded s 24 660352889118835851 x y z := applyCheck pass160 mark
#print axioms donor160
end C24Far
