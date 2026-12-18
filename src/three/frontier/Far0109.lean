import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p109_0 : List Key := [(265037487189017803, 0, 44, 47)]
theorem checked109_0 : p109_0.all (fun (_,x,y,z) => !possible 265037487189017803 x y z) = true := by decide +kernel
def p109_1 : List Key := [(265037487189017803, 0, 47, 44), (265037487189017803, 20, 44, 47)]
theorem checked109_1 : p109_1.all (fun (_,x,y,z) => !possible 265037487189017803 x y z) = true := by decide +kernel
def p109_2 : List Key := [(265037487189017803, 20, 47, 44), (265037487189017803, 44, 0, 20)]
theorem checked109_2 : p109_2.all (fun (_,x,y,z) => !possible 265037487189017803 x y z) = true := by decide +kernel
def p109_3 : List Key := [(265037487189017803, 44, 20, 0), (265037487189017803, 47, 0, 20)]
theorem checked109_3 : p109_3.all (fun (_,x,y,z) => !possible 265037487189017803 x y z) = true := by decide +kernel
def p109_4 : List Key := [(265037487189017803, 47, 20, 0)]
theorem checked109_4 : p109_4.all (fun (_,x,y,z) => !possible 265037487189017803 x y z) = true := by decide +kernel
theorem pass109 : accepted 265037487189017803 3155182795 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 265037487189017803 3155182795 = p109_0 ++ p109_1 ++ p109_2 ++ p109_3 ++ p109_4 from by decide +kernel]
  simp only [List.all_append,checked109_0,checked109_1,checked109_2,checked109_3,checked109_4,Bool.and_self]
theorem donor109 {s x y z : Nat} (mark : Marked 24 s 265037487189017803 x y z) :
    LightExcluded s 24 265037487189017803 x y z := applyCheck pass109 mark
#print axioms donor109
end C24Far
