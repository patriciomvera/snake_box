import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p184_0 : List Key := [(840260412607075467, 0, 22, 38), (840260412607075467, 0, 38, 22)]
theorem checked184_0 : p184_0.all (fun (_,x,y,z) => !possible 840260412607075467 x y z) = true := by decide +kernel
def p184_1 : List Key := [(840260412607075467, 22, 0, 48), (840260412607075467, 22, 48, 0)]
theorem checked184_1 : p184_1.all (fun (_,x,y,z) => !possible 840260412607075467 x y z) = true := by decide +kernel
def p184_2 : List Key := [(840260412607075467, 38, 0, 48), (840260412607075467, 38, 48, 0)]
theorem checked184_2 : p184_2.all (fun (_,x,y,z) => !possible 840260412607075467 x y z) = true := by decide +kernel
def p184_3 : List Key := [(840260412607075467, 48, 22, 38)]
theorem checked184_3 : p184_3.all (fun (_,x,y,z) => !possible 840260412607075467 x y z) = true := by decide +kernel
def p184_4 : List Key := [(840260412607075467, 48, 38, 22)]
theorem checked184_4 : p184_4.all (fun (_,x,y,z) => !possible 840260412607075467 x y z) = true := by decide +kernel
theorem pass184 : accepted 840260412607075467 840255722431221899 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 840260412607075467 840255722431221899 = p184_0 ++ p184_1 ++ p184_2 ++ p184_3 ++ p184_4 from by decide +kernel]
  simp only [List.all_append,checked184_0,checked184_1,checked184_2,checked184_3,checked184_4,Bool.and_self]
theorem donor184 {s x y z : Nat} (mark : Marked 24 s 840260412607075467 x y z) :
    LightExcluded s 24 840260412607075467 x y z := applyCheck pass184 mark
#print axioms donor184
end C24Far
