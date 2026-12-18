import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p186_0 : List Key := [(840326383305786507, 0, 34, 48)]
theorem checked186_0 : p186_0.all (fun (_,x,y,z) => !possible 840326383305786507 x y z) = true := by decide +kernel
def p186_1 : List Key := [(840326383305786507, 0, 48, 34)]
theorem checked186_1 : p186_1.all (fun (_,x,y,z) => !possible 840326383305786507 x y z) = true := by decide +kernel
def p186_2 : List Key := [(840326383305786507, 10, 34, 48)]
theorem checked186_2 : p186_2.all (fun (_,x,y,z) => !possible 840326383305786507 x y z) = true := by decide +kernel
def p186_3 : List Key := [(840326383305786507, 10, 48, 34)]
theorem checked186_3 : p186_3.all (fun (_,x,y,z) => !possible 840326383305786507 x y z) = true := by decide +kernel
def p186_4 : List Key := [(840326383305786507, 34, 0, 10), (840326383305786507, 34, 10, 0)]
theorem checked186_4 : p186_4.all (fun (_,x,y,z) => !possible 840326383305786507 x y z) = true := by decide +kernel
def p186_5 : List Key := [(840326383305786507, 48, 0, 10), (840326383305786507, 48, 10, 0)]
theorem checked186_5 : p186_5.all (fun (_,x,y,z) => !possible 840326383305786507 x y z) = true := by decide +kernel
theorem pass186 : accepted 840326383305786507 3025437835 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 840326383305786507 3025437835 = p186_0 ++ p186_1 ++ p186_2 ++ p186_3 ++ p186_4 ++ p186_5 from by decide +kernel]
  simp only [List.all_append,checked186_0,checked186_1,checked186_2,checked186_3,checked186_4,checked186_5,Bool.and_self]
theorem donor186 {s x y z : Nat} (mark : Marked 24 s 840326383305786507 x y z) :
    LightExcluded s 24 840326383305786507 x y z := applyCheck pass186 mark
#print axioms donor186
end C24Far
