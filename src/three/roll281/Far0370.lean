import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p370_0 : List Key := [(5209287287618192523, 0, 37, 48), (5209287287618192523, 0, 48, 37)]
theorem checked370_0 : p370_0.all (fun (_,x,y,z) => !possible 5209287287618192523 x y z) = true := by decide +kernel
def p370_1 : List Key := [(5209287287618192523, 37, 0, 62), (5209287287618192523, 37, 62, 0), (5209287287618192523, 48, 0, 62)]
theorem checked370_1 : p370_1.all (fun (_,x,y,z) => !possible 5209287287618192523 x y z) = true := by decide +kernel
def p370_2 : List Key := [(5209287287618192523, 48, 62, 0), (5209287287618192523, 62, 37, 48), (5209287287618192523, 62, 48, 37)]
theorem checked370_2 : p370_2.all (fun (_,x,y,z) => !possible 5209287287618192523 x y z) = true := by decide +kernel
theorem pass370 : accepted 5209287287618192523 4629700417598571659 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5209287287618192523 4629700417598571659 = p370_0 ++ p370_1 ++ p370_2 from by decide +kernel]
  simp only [List.all_append,checked370_0,checked370_1,checked370_2,Bool.and_self]
theorem donor370 {s x y z : Nat} (mark : Marked 24 s 5209287287618192523 x y z) :
    LightExcluded s 24 5209287287618192523 x y z := applyCheck pass370 mark
#print axioms donor370
end C24Far
