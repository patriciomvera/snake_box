import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p215_0 : List Key := [(1282151711201338507, 0, 20, 37), (1282151711201338507, 0, 37, 20), (1282151711201338507, 20, 0, 41), (1282151711201338507, 20, 41, 0)]
theorem checked215_0 : p215_0.all (fun (_,x,y,z) => !possible 1282151711201338507 x y z) = true := by decide +kernel
def p215_1 : List Key := [(1282151711201338507, 37, 0, 41), (1282151711201338507, 37, 41, 0), (1282151711201338507, 41, 20, 37)]
theorem checked215_1 : p215_1.all (fun (_,x,y,z) => !possible 1282151711201338507 x y z) = true := by decide +kernel
def p215_2 : List Key := [(1282151711201338507, 41, 37, 20)]
theorem checked215_2 : p215_2.all (fun (_,x,y,z) => !possible 1282151711201338507 x y z) = true := by decide +kernel
theorem pass215 : accepted 1282151711201338507 15393934582923 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1282151711201338507 15393934582923 = p215_0 ++ p215_1 ++ p215_2 from by decide +kernel]
  simp only [List.all_append,checked215_0,checked215_1,checked215_2,Bool.and_self]
theorem donor215 {s x y z : Nat} (mark : Marked 24 s 1282151711201338507 x y z) :
    LightExcluded s 24 1282151711201338507 x y z := applyCheck pass215 mark
#print axioms donor215
end C24Far
