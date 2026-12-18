import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p348_0 : List Key := [(4856161536016928971, 0, 47, 62), (4856161536016928971, 0, 62, 47)]
theorem checked348_0 : p348_0.all (fun (_,x,y,z) => !possible 4856161536016928971 x y z) = true := by decide +kernel
def p348_1 : List Key := [(4856161536016928971, 36, 47, 62), (4856161536016928971, 36, 62, 47)]
theorem checked348_1 : p348_1.all (fun (_,x,y,z) => !possible 4856161536016928971 x y z) = true := by decide +kernel
def p348_2 : List Key := [(4856161536016928971, 47, 0, 36), (4856161536016928971, 47, 36, 0)]
theorem checked348_2 : p348_2.all (fun (_,x,y,z) => !possible 4856161536016928971 x y z) = true := by decide +kernel
def p348_3 : List Key := [(4856161536016928971, 62, 0, 36), (4856161536016928971, 62, 36, 0)]
theorem checked348_3 : p348_3.all (fun (_,x,y,z) => !possible 4856161536016928971 x y z) = true := by decide +kernel
theorem pass348 : accepted 4856161536016928971 9007405684773067 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4856161536016928971 9007405684773067 = p348_0 ++ p348_1 ++ p348_2 ++ p348_3 from by decide +kernel]
  simp only [List.all_append,checked348_0,checked348_1,checked348_2,checked348_3,Bool.and_self]
theorem donor348 {s x y z : Nat} (mark : Marked 24 s 4856161536016928971 x y z) :
    LightExcluded s 24 4856161536016928971 x y z := applyCheck pass348 mark
#print axioms donor348
end C24Far
