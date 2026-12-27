import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p212_0 : List Key := [(1281905507567714443, 0, 49, 56), (1281905507567714443, 0, 56, 49)]
theorem checked212_0 : p212_0.all (fun (_,x,y,z) => !possible 1281905507567714443 x y z) = true := by decide +kernel
def p212_1 : List Key := [(1281905507567714443, 20, 49, 56)]
theorem checked212_1 : p212_1.all (fun (_,x,y,z) => !possible 1281905507567714443 x y z) = true := by decide +kernel
def p212_2 : List Key := [(1281905507567714443, 20, 56, 49), (1281905507567714443, 49, 0, 20)]
theorem checked212_2 : p212_2.all (fun (_,x,y,z) => !possible 1281905507567714443 x y z) = true := by decide +kernel
def p212_3 : List Key := [(1281905507567714443, 49, 20, 0), (1281905507567714443, 56, 0, 20)]
theorem checked212_3 : p212_3.all (fun (_,x,y,z) => !possible 1281905507567714443 x y z) = true := by decide +kernel
def p212_4 : List Key := [(1281905507567714443, 56, 20, 0)]
theorem checked212_4 : p212_4.all (fun (_,x,y,z) => !possible 1281905507567714443 x y z) = true := by decide +kernel
theorem pass212 : accepted 1281905507567714443 1848688779 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1281905507567714443 1848688779 = p212_0 ++ p212_1 ++ p212_2 ++ p212_3 ++ p212_4 from by decide +kernel]
  simp only [List.all_append,checked212_0,checked212_1,checked212_2,checked212_3,checked212_4,Bool.and_self]
theorem donor212 {s x y z : Nat} (mark : Marked 24 s 1281905507567714443 x y z) :
    LightExcluded s 24 1281905507567714443 x y z := applyCheck pass212 mark
#print axioms donor212
end C24Far
