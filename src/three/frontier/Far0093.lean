import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p93_0 : List Key := [(263775264487805067, 0, 34, 48)]
theorem checked93_0 : p93_0.all (fun (_,x,y,z) => !possible 263775264487805067 x y z) = true := by decide +kernel
def p93_1 : List Key := [(263775264487805067, 0, 48, 34), (263775264487805067, 34, 0, 51)]
theorem checked93_1 : p93_1.all (fun (_,x,y,z) => !possible 263775264487805067 x y z) = true := by decide +kernel
def p93_2 : List Key := [(263775264487805067, 34, 51, 0), (263775264487805067, 48, 0, 51)]
theorem checked93_2 : p93_2.all (fun (_,x,y,z) => !possible 263775264487805067 x y z) = true := by decide +kernel
def p93_3 : List Key := [(263775264487805067, 48, 51, 0)]
theorem checked93_3 : p93_3.all (fun (_,x,y,z) => !possible 263775264487805067 x y z) = true := by decide +kernel
def p93_4 : List Key := [(263775264487805067, 51, 34, 48)]
theorem checked93_4 : p93_4.all (fun (_,x,y,z) => !possible 263775264487805067 x y z) = true := by decide +kernel
def p93_5 : List Key := [(263775264487805067, 51, 48, 34)]
theorem checked93_5 : p93_5.all (fun (_,x,y,z) => !possible 263775264487805067 x y z) = true := by decide +kernel
theorem pass93 : accepted 263775264487805067 47305597054652555 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263775264487805067 47305597054652555 = p93_0 ++ p93_1 ++ p93_2 ++ p93_3 ++ p93_4 ++ p93_5 from by decide +kernel]
  simp only [List.all_append,checked93_0,checked93_1,checked93_2,checked93_3,checked93_4,checked93_5,Bool.and_self]
theorem donor93 {s x y z : Nat} (mark : Marked 24 s 263775264487805067 x y z) :
    LightExcluded s 24 263775264487805067 x y z := applyCheck pass93 mark
#print axioms donor93
end C24Far
