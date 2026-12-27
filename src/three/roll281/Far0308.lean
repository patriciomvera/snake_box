import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p308_0 : List Key := [(3198443385371545739, 0, 18, 36)]
theorem checked308_0 : p308_0.all (fun (_,x,y,z) => !possible 3198443385371545739 x y z) = true := by decide +kernel
def p308_1 : List Key := [(3198443385371545739, 0, 36, 18)]
theorem checked308_1 : p308_1.all (fun (_,x,y,z) => !possible 3198443385371545739 x y z) = true := by decide +kernel
def p308_2 : List Key := [(3198443385371545739, 18, 0, 48)]
theorem checked308_2 : p308_2.all (fun (_,x,y,z) => !possible 3198443385371545739 x y z) = true := by decide +kernel
def p308_3 : List Key := [(3198443385371545739, 18, 48, 0)]
theorem checked308_3 : p308_3.all (fun (_,x,y,z) => !possible 3198443385371545739 x y z) = true := by decide +kernel
def p308_4 : List Key := [(3198443385371545739, 36, 0, 48)]
theorem checked308_4 : p308_4.all (fun (_,x,y,z) => !possible 3198443385371545739 x y z) = true := by decide +kernel
def p308_5 : List Key := [(3198443385371545739, 36, 48, 0)]
theorem checked308_5 : p308_5.all (fun (_,x,y,z) => !possible 3198443385371545739 x y z) = true := by decide +kernel
def p308_6 : List Key := [(3198443385371545739, 48, 18, 36), (3198443385371545739, 48, 36, 18)]
theorem checked308_6 : p308_6.all (fun (_,x,y,z) => !possible 3198443385371545739 x y z) = true := by decide +kernel
theorem pass308 : accepted 3198443385371545739 3180428643260223627 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3198443385371545739 3180428643260223627 = p308_0 ++ p308_1 ++ p308_2 ++ p308_3 ++ p308_4 ++ p308_5 ++ p308_6 from by decide +kernel]
  simp only [List.all_append,checked308_0,checked308_1,checked308_2,checked308_3,checked308_4,checked308_5,checked308_6,Bool.and_self]
theorem donor308 {s x y z : Nat} (mark : Marked 24 s 3198443385371545739 x y z) :
    LightExcluded s 24 3198443385371545739 x y z := applyCheck pass308 mark
#print axioms donor308
end C24Far
