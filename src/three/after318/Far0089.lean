import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p89_0 : List Key := [(263757945032192139, 0, 48, 51)]
theorem checked89_0 : p89_0.all (fun (_,x,y,z) => !possible 263757945032192139 x y z) = true := by decide +kernel
def p89_1 : List Key := [(263757945032192139, 0, 51, 48)]
theorem checked89_1 : p89_1.all (fun (_,x,y,z) => !possible 263757945032192139 x y z) = true := by decide +kernel
def p89_2 : List Key := [(263757945032192139, 27, 48, 51)]
theorem checked89_2 : p89_2.all (fun (_,x,y,z) => !possible 263757945032192139 x y z) = true := by decide +kernel
def p89_3 : List Key := [(263757945032192139, 27, 51, 48), (263757945032192139, 48, 0, 27)]
theorem checked89_3 : p89_3.all (fun (_,x,y,z) => !possible 263757945032192139 x y z) = true := by decide +kernel
def p89_4 : List Key := [(263757945032192139, 48, 27, 0), (263757945032192139, 51, 0, 27), (263757945032192139, 51, 27, 0)]
theorem checked89_4 : p89_4.all (fun (_,x,y,z) => !possible 263757945032192139 x y z) = true := by decide +kernel
theorem pass89 : accepted 263757945032192139 475312267 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263757945032192139 475312267 = p89_0 ++ p89_1 ++ p89_2 ++ p89_3 ++ p89_4 from by decide +kernel]
  simp only [List.all_append,checked89_0,checked89_1,checked89_2,checked89_3,checked89_4,Bool.and_self]
theorem donor89 {s x y z : Nat} (mark : Marked 24 s 263757945032192139 x y z) :
    LightExcluded s 24 263757945032192139 x y z := applyCheck pass89 mark
#print axioms donor89
end C24Far
