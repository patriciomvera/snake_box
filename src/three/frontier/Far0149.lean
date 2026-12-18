import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p149_0 : List Key := [(651653553119872139, 0, 34, 59), (651653553119872139, 0, 59, 34), (651653553119872139, 25, 34, 59), (651653553119872139, 25, 59, 34)]
theorem checked149_0 : p149_0.all (fun (_,x,y,z) => !possible 651653553119872139 x y z) = true := by decide +kernel
def p149_1 : List Key := [(651653553119872139, 34, 0, 25), (651653553119872139, 34, 25, 0), (651653553119872139, 59, 0, 25), (651653553119872139, 59, 25, 0)]
theorem checked149_1 : p149_1.all (fun (_,x,y,z) => !possible 651653553119872139 x y z) = true := by decide +kernel
theorem pass149 : accepted 651653553119872139 911525003 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 651653553119872139 911525003 = p149_0 ++ p149_1 from by decide +kernel]
  simp only [List.all_append,checked149_0,checked149_1,Bool.and_self]
theorem donor149 {s x y z : Nat} (mark : Marked 24 s 651653553119872139 x y z) :
    LightExcluded s 24 651653553119872139 x y z := applyCheck pass149 mark
#print axioms donor149
end C24Far
