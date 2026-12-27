import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p217_0 : List Key := [(1282151729453899915, 0, 34, 41), (1282151729453899915, 0, 41, 34), (1282151729453899915, 34, 0, 37)]
theorem checked217_0 : p217_0.all (fun (_,x,y,z) => !possible 1282151729453899915 x y z) = true := by decide +kernel
def p217_1 : List Key := [(1282151729453899915, 34, 37, 0), (1282151729453899915, 37, 34, 41)]
theorem checked217_1 : p217_1.all (fun (_,x,y,z) => !possible 1282151729453899915 x y z) = true := by decide +kernel
def p217_2 : List Key := [(1282151729453899915, 37, 41, 34), (1282151729453899915, 41, 0, 37)]
theorem checked217_2 : p217_2.all (fun (_,x,y,z) => !possible 1282151729453899915 x y z) = true := by decide +kernel
def p217_3 : List Key := [(1282151729453899915, 41, 37, 0)]
theorem checked217_3 : p217_3.all (fun (_,x,y,z) => !possible 1282151729453899915 x y z) = true := by decide +kernel
theorem pass217 : accepted 1282151729453899915 1282136319111241867 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1282151729453899915 1282136319111241867 = p217_0 ++ p217_1 ++ p217_2 ++ p217_3 from by decide +kernel]
  simp only [List.all_append,checked217_0,checked217_1,checked217_2,checked217_3,Bool.and_self]
theorem donor217 {s x y z : Nat} (mark : Marked 24 s 1282151729453899915 x y z) :
    LightExcluded s 24 1282151729453899915 x y z := applyCheck pass217 mark
#print axioms donor217
end C24Far
