import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p233_0 : List Key := [(1282186965364555915, 0, 38, 42), (1282186965364555915, 0, 42, 38)]
theorem checked233_0 : p233_0.all (fun (_,x,y,z) => !possible 1282186965364555915 x y z) = true := by decide +kernel
def p233_1 : List Key := [(1282186965364555915, 20, 38, 42), (1282186965364555915, 20, 42, 38)]
theorem checked233_1 : p233_1.all (fun (_,x,y,z) => !possible 1282186965364555915 x y z) = true := by decide +kernel
def p233_2 : List Key := [(1282186965364555915, 38, 0, 20), (1282186965364555915, 38, 20, 0)]
theorem checked233_2 : p233_2.all (fun (_,x,y,z) => !possible 1282186965364555915 x y z) = true := by decide +kernel
def p233_3 : List Key := [(1282186965364555915, 42, 0, 20), (1282186965364555915, 42, 20, 0)]
theorem checked233_3 : p233_3.all (fun (_,x,y,z) => !possible 1282186965364555915 x y z) = true := by decide +kernel
theorem pass233 : accepted 1282186965364555915 1848688779 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1282186965364555915 1848688779 = p233_0 ++ p233_1 ++ p233_2 ++ p233_3 from by decide +kernel]
  simp only [List.all_append,checked233_0,checked233_1,checked233_2,checked233_3,Bool.and_self]
theorem donor233 {s x y z : Nat} (mark : Marked 24 s 1282186965364555915 x y z) :
    LightExcluded s 24 1282186965364555915 x y z := applyCheck pass233 mark
#print axioms donor233
end C24Far
