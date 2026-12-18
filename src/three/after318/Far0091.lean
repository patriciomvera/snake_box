import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p91_0 : List Key := [(263757945569058955, 0, 48, 51)]
theorem checked91_0 : p91_0.all (fun (_,x,y,z) => !possible 263757945569058955 x y z) = true := by decide +kernel
def p91_1 : List Key := [(263757945569058955, 0, 51, 48)]
theorem checked91_1 : p91_1.all (fun (_,x,y,z) => !possible 263757945569058955 x y z) = true := by decide +kernel
def p91_2 : List Key := [(263757945569058955, 27, 48, 51)]
theorem checked91_2 : p91_2.all (fun (_,x,y,z) => !possible 263757945569058955 x y z) = true := by decide +kernel
def p91_3 : List Key := [(263757945569058955, 27, 51, 48), (263757945569058955, 48, 0, 27)]
theorem checked91_3 : p91_3.all (fun (_,x,y,z) => !possible 263757945569058955 x y z) = true := by decide +kernel
def p91_4 : List Key := [(263757945569058955, 48, 27, 0), (263757945569058955, 51, 0, 27), (263757945569058955, 51, 27, 0)]
theorem checked91_4 : p91_4.all (fun (_,x,y,z) => !possible 263757945569058955 x y z) = true := by decide +kernel
theorem pass91 : accepted 263757945569058955 1012179083 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263757945569058955 1012179083 = p91_0 ++ p91_1 ++ p91_2 ++ p91_3 ++ p91_4 from by decide +kernel]
  simp only [List.all_append,checked91_0,checked91_1,checked91_2,checked91_3,checked91_4,Bool.and_self]
theorem donor91 {s x y z : Nat} (mark : Marked 24 s 263757945569058955 x y z) :
    LightExcluded s 24 263757945569058955 x y z := applyCheck pass91 mark
#print axioms donor91
end C24Far
