import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p165_0 : List Key := [(669695372564664459, 0, 12, 37), (669695372564664459, 0, 37, 12)]
theorem checked165_0 : p165_0.all (fun (_,x,y,z) => !possible 669695372564664459 x y z) = true := by decide +kernel
def p165_1 : List Key := [(669695372564664459, 12, 0, 26), (669695372564664459, 12, 26, 0), (669695372564664459, 26, 12, 37), (669695372564664459, 26, 37, 12)]
theorem checked165_1 : p165_1.all (fun (_,x,y,z) => !possible 669695372564664459 x y z) = true := by decide +kernel
def p165_2 : List Key := [(669695372564664459, 37, 0, 26), (669695372564664459, 37, 26, 0)]
theorem checked165_2 : p165_2.all (fun (_,x,y,z) => !possible 669695372564664459 x y z) = true := by decide +kernel
theorem pass165 : accepted 669695372564664459 669642458567573643 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 669695372564664459 669642458567573643 = p165_0 ++ p165_1 ++ p165_2 from by decide +kernel]
  simp only [List.all_append,checked165_0,checked165_1,checked165_2,Bool.and_self]
theorem donor165 {s x y z : Nat} (mark : Marked 24 s 669695372564664459 x y z) :
    LightExcluded s 24 669695372564664459 x y z := applyCheck pass165 mark
#print axioms donor165
end C24Far
