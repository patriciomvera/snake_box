import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p218_0 : List Key := [(1282151798172336267, 0, 41, 44), (1282151798172336267, 0, 44, 41), (1282151798172336267, 20, 41, 44)]
theorem checked218_0 : p218_0.all (fun (_,x,y,z) => !possible 1282151798172336267 x y z) = true := by decide +kernel
def p218_1 : List Key := [(1282151798172336267, 20, 44, 41), (1282151798172336267, 41, 0, 20)]
theorem checked218_1 : p218_1.all (fun (_,x,y,z) => !possible 1282151798172336267 x y z) = true := by decide +kernel
def p218_2 : List Key := [(1282151798172336267, 41, 20, 0), (1282151798172336267, 44, 0, 20)]
theorem checked218_2 : p218_2.all (fun (_,x,y,z) => !possible 1282151798172336267 x y z) = true := by decide +kernel
def p218_3 : List Key := [(1282151798172336267, 44, 20, 0)]
theorem checked218_3 : p218_3.all (fun (_,x,y,z) => !possible 1282151798172336267 x y z) = true := by decide +kernel
theorem pass218 : accepted 1282151798172336267 1848688779 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1282151798172336267 1848688779 = p218_0 ++ p218_1 ++ p218_2 ++ p218_3 from by decide +kernel]
  simp only [List.all_append,checked218_0,checked218_1,checked218_2,checked218_3,Bool.and_self]
theorem donor218 {s x y z : Nat} (mark : Marked 24 s 1282151798172336267 x y z) :
    LightExcluded s 24 1282151798172336267 x y z := applyCheck pass218 mark
#print axioms donor218
end C24Far
