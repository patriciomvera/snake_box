import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p432_0 : List Key := [(5307575108289987723, 0, 56, 62)]
theorem checked432_0 : p432_0.all (fun (_,x,y,z) => !possible 5307575108289987723 x y z) = true := by decide +kernel
def p432_1 : List Key := [(5307575108289987723, 0, 62, 56)]
theorem checked432_1 : p432_1.all (fun (_,x,y,z) => !possible 5307575108289987723 x y z) = true := by decide +kernel
def p432_2 : List Key := [(5307575108289987723, 10, 56, 62)]
theorem checked432_2 : p432_2.all (fun (_,x,y,z) => !possible 5307575108289987723 x y z) = true := by decide +kernel
def p432_3 : List Key := [(5307575108289987723, 10, 62, 56)]
theorem checked432_3 : p432_3.all (fun (_,x,y,z) => !possible 5307575108289987723 x y z) = true := by decide +kernel
def p432_4 : List Key := [(5307575108289987723, 56, 0, 10)]
theorem checked432_4 : p432_4.all (fun (_,x,y,z) => !possible 5307575108289987723 x y z) = true := by decide +kernel
def p432_5 : List Key := [(5307575108289987723, 56, 10, 0), (5307575108289987723, 62, 0, 10)]
theorem checked432_5 : p432_5.all (fun (_,x,y,z) => !possible 5307575108289987723 x y z) = true := by decide +kernel
def p432_6 : List Key := [(5307575108289987723, 62, 10, 0)]
theorem checked432_6 : p432_6.all (fun (_,x,y,z) => !possible 5307575108289987723 x y z) = true := by decide +kernel
theorem pass432 : accepted 5307575108289987723 3025437835 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5307575108289987723 3025437835 = p432_0 ++ p432_1 ++ p432_2 ++ p432_3 ++ p432_4 ++ p432_5 ++ p432_6 from by decide +kernel]
  simp only [List.all_append,checked432_0,checked432_1,checked432_2,checked432_3,checked432_4,checked432_5,checked432_6,Bool.and_self]
theorem donor432 {s x y z : Nat} (mark : Marked 24 s 5307575108289987723 x y z) :
    LightExcluded s 24 5307575108289987723 x y z := applyCheck pass432 mark
#print axioms donor432
end C24Far
