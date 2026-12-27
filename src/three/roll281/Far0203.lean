import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p203_0 : List Key := [(1264155181737870475, 0, 55, 60), (1264155181737870475, 0, 60, 55), (1264155181737870475, 38, 55, 60), (1264155181737870475, 38, 60, 55), (1264155181737870475, 55, 0, 38)]
theorem checked203_0 : p203_0.all (fun (_,x,y,z) => !possible 1264155181737870475 x y z) = true := by decide +kernel
def p203_1 : List Key := [(1264155181737870475, 55, 38, 0), (1264155181737870475, 60, 0, 38), (1264155181737870475, 60, 38, 0)]
theorem checked203_1 : p203_1.all (fun (_,x,y,z) => !possible 1264155181737870475 x y z) = true := by decide +kernel
theorem pass203 : accepted 1264155181737870475 51061330314379 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1264155181737870475 51061330314379 = p203_0 ++ p203_1 from by decide +kernel]
  simp only [List.all_append,checked203_0,checked203_1,Bool.and_self]
theorem donor203 {s x y z : Nat} (mark : Marked 24 s 1264155181737870475 x y z) :
    LightExcluded s 24 1264155181737870475 x y z := applyCheck pass203 mark
#print axioms donor203
end C24Far
