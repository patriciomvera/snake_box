import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p429_0 : List Key := [(5307575106142512267, 0, 56, 62)]
theorem checked429_0 : p429_0.all (fun (_,x,y,z) => !possible 5307575106142512267 x y z) = true := by decide +kernel
def p429_1 : List Key := [(5307575106142512267, 0, 62, 56)]
theorem checked429_1 : p429_1.all (fun (_,x,y,z) => !possible 5307575106142512267 x y z) = true := by decide +kernel
def p429_2 : List Key := [(5307575106142512267, 10, 56, 62)]
theorem checked429_2 : p429_2.all (fun (_,x,y,z) => !possible 5307575106142512267 x y z) = true := by decide +kernel
def p429_3 : List Key := [(5307575106142512267, 10, 62, 56)]
theorem checked429_3 : p429_3.all (fun (_,x,y,z) => !possible 5307575106142512267 x y z) = true := by decide +kernel
def p429_4 : List Key := [(5307575106142512267, 56, 0, 10), (5307575106142512267, 56, 10, 0)]
theorem checked429_4 : p429_4.all (fun (_,x,y,z) => !possible 5307575106142512267 x y z) = true := by decide +kernel
def p429_5 : List Key := [(5307575106142512267, 62, 0, 10)]
theorem checked429_5 : p429_5.all (fun (_,x,y,z) => !possible 5307575106142512267 x y z) = true := by decide +kernel
def p429_6 : List Key := [(5307575106142512267, 62, 10, 0)]
theorem checked429_6 : p429_6.all (fun (_,x,y,z) => !possible 5307575106142512267 x y z) = true := by decide +kernel
theorem pass429 : accepted 5307575106142512267 877962379 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5307575106142512267 877962379 = p429_0 ++ p429_1 ++ p429_2 ++ p429_3 ++ p429_4 ++ p429_5 ++ p429_6 from by decide +kernel]
  simp only [List.all_append,checked429_0,checked429_1,checked429_2,checked429_3,checked429_4,checked429_5,checked429_6,Bool.and_self]
theorem donor429 {s x y z : Nat} (mark : Marked 24 s 5307575106142512267 x y z) :
    LightExcluded s 24 5307575106142512267 x y z := applyCheck pass429 mark
#print axioms donor429
end C24Far
