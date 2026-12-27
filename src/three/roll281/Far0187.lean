import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p187_0 : List Key := [(856978261418468555, 0, 13, 20), (856978261418468555, 0, 20, 13)]
theorem checked187_0 : p187_0.all (fun (_,x,y,z) => !possible 856978261418468555 x y z) = true := by decide +kernel
def p187_1 : List Key := [(856978261418468555, 13, 0, 47), (856978261418468555, 13, 47, 0)]
theorem checked187_1 : p187_1.all (fun (_,x,y,z) => !possible 856978261418468555 x y z) = true := by decide +kernel
def p187_2 : List Key := [(856978261418468555, 20, 0, 47), (856978261418468555, 20, 47, 0)]
theorem checked187_2 : p187_2.all (fun (_,x,y,z) => !possible 856978261418468555 x y z) = true := by decide +kernel
def p187_3 : List Key := [(856978261418468555, 47, 13, 20), (856978261418468555, 47, 20, 13)]
theorem checked187_3 : p187_3.all (fun (_,x,y,z) => !possible 856978261418468555 x y z) = true := by decide +kernel
theorem pass187 : accepted 856978261418468555 856978260612105419 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 856978261418468555 856978260612105419 = p187_0 ++ p187_1 ++ p187_2 ++ p187_3 from by decide +kernel]
  simp only [List.all_append,checked187_0,checked187_1,checked187_2,checked187_3,Bool.and_self]
theorem donor187 {s x y z : Nat} (mark : Marked 24 s 856978261418468555 x y z) :
    LightExcluded s 24 856978261418468555 x y z := applyCheck pass187 mark
#print axioms donor187
end C24Far
