import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p90_0 : List Key := [(263757945032200331, 0, 48, 51), (263757945032200331, 0, 51, 48)]
theorem checked90_0 : p90_0.all (fun (_,x,y,z) => !possible 263757945032200331 x y z) = true := by decide +kernel
def p90_1 : List Key := [(263757945032200331, 27, 48, 51)]
theorem checked90_1 : p90_1.all (fun (_,x,y,z) => !possible 263757945032200331 x y z) = true := by decide +kernel
def p90_2 : List Key := [(263757945032200331, 27, 51, 48), (263757945032200331, 48, 0, 27)]
theorem checked90_2 : p90_2.all (fun (_,x,y,z) => !possible 263757945032200331 x y z) = true := by decide +kernel
def p90_3 : List Key := [(263757945032200331, 48, 27, 0), (263757945032200331, 51, 0, 27), (263757945032200331, 51, 27, 0)]
theorem checked90_3 : p90_3.all (fun (_,x,y,z) => !possible 263757945032200331 x y z) = true := by decide +kernel
theorem pass90 : accepted 263757945032200331 475320459 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263757945032200331 475320459 = p90_0 ++ p90_1 ++ p90_2 ++ p90_3 from by decide +kernel]
  simp only [List.all_append,checked90_0,checked90_1,checked90_2,checked90_3,Bool.and_self]
theorem donor90 {s x y z : Nat} (mark : Marked 24 s 263757945032200331 x y z) :
    LightExcluded s 24 263757945032200331 x y z := applyCheck pass90 mark
#print axioms donor90
end C24Far
