import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p350_0 : List Key := [(4856723406034333899, 0, 47, 62), (4856723406034333899, 0, 62, 47)]
theorem checked350_0 : p350_0.all (fun (_,x,y,z) => !possible 4856723406034333899 x y z) = true := by decide +kernel
def p350_1 : List Key := [(4856723406034333899, 36, 47, 62), (4856723406034333899, 36, 62, 47)]
theorem checked350_1 : p350_1.all (fun (_,x,y,z) => !possible 4856723406034333899 x y z) = true := by decide +kernel
def p350_2 : List Key := [(4856723406034333899, 47, 0, 36), (4856723406034333899, 47, 36, 0)]
theorem checked350_2 : p350_2.all (fun (_,x,y,z) => !possible 4856723406034333899 x y z) = true := by decide +kernel
def p350_3 : List Key := [(4856723406034333899, 62, 0, 36), (4856723406034333899, 62, 36, 0)]
theorem checked350_3 : p350_3.all (fun (_,x,y,z) => !possible 4856723406034333899 x y z) = true := by decide +kernel
theorem pass350 : accepted 4856723406034333899 225743140382863563 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4856723406034333899 225743140382863563 = p350_0 ++ p350_1 ++ p350_2 ++ p350_3 from by decide +kernel]
  simp only [List.all_append,checked350_0,checked350_1,checked350_2,checked350_3,Bool.and_self]
theorem donor350 {s x y z : Nat} (mark : Marked 24 s 4856723406034333899 x y z) :
    LightExcluded s 24 4856723406034333899 x y z := applyCheck pass350 mark
#print axioms donor350
end C24Far
