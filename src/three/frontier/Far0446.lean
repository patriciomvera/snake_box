import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p446_0 : List Key := [(5840722798354661515, 0, 21, 49), (5840722798354661515, 0, 49, 21)]
theorem checked446_0 : p446_0.all (fun (_,x,y,z) => !possible 5840722798354661515 x y z) = true := by decide +kernel
def p446_1 : List Key := [(5840722798354661515, 21, 0, 43), (5840722798354661515, 21, 43, 0), (5840722798354661515, 43, 21, 49)]
theorem checked446_1 : p446_1.all (fun (_,x,y,z) => !possible 5840722798354661515 x y z) = true := by decide +kernel
def p446_2 : List Key := [(5840722798354661515, 43, 49, 21), (5840722798354661515, 49, 0, 43), (5840722798354661515, 49, 43, 0)]
theorem checked446_2 : p446_2.all (fun (_,x,y,z) => !possible 5840722798354661515 x y z) = true := by decide +kernel
theorem pass446 : accepted 5840722798354661515 5836782148673110155 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5840722798354661515 5836782148673110155 = p446_0 ++ p446_1 ++ p446_2 from by decide +kernel]
  simp only [List.all_append,checked446_0,checked446_1,checked446_2,Bool.and_self]
theorem donor446 {s x y z : Nat} (mark : Marked 24 s 5840722798354661515 x y z) :
    LightExcluded s 24 5840722798354661515 x y z := applyCheck pass446 mark
#print axioms donor446
end C24Far
