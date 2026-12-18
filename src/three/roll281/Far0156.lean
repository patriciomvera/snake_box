import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p156_0 : List Key := [(651680974055444619, 0, 12, 37), (651680974055444619, 0, 37, 12)]
theorem checked156_0 : p156_0.all (fun (_,x,y,z) => !possible 651680974055444619 x y z) = true := by decide +kernel
def p156_1 : List Key := [(651680974055444619, 12, 0, 38), (651680974055444619, 12, 38, 0)]
theorem checked156_1 : p156_1.all (fun (_,x,y,z) => !possible 651680974055444619 x y z) = true := by decide +kernel
def p156_2 : List Key := [(651680974055444619, 37, 0, 38), (651680974055444619, 37, 38, 0)]
theorem checked156_2 : p156_2.all (fun (_,x,y,z) => !possible 651680974055444619 x y z) = true := by decide +kernel
def p156_3 : List Key := [(651680974055444619, 38, 12, 37), (651680974055444619, 38, 37, 12)]
theorem checked156_3 : p156_3.all (fun (_,x,y,z) => !possible 651680974055444619 x y z) = true := by decide +kernel
theorem pass156 : accepted 651680974055444619 651628060058353803 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 651680974055444619 651628060058353803 = p156_0 ++ p156_1 ++ p156_2 ++ p156_3 from by decide +kernel]
  simp only [List.all_append,checked156_0,checked156_1,checked156_2,checked156_3,Bool.and_self]
theorem donor156 {s x y z : Nat} (mark : Marked 24 s 651680974055444619 x y z) :
    LightExcluded s 24 651680974055444619 x y z := applyCheck pass156 mark
#print axioms donor156
end C24Far
