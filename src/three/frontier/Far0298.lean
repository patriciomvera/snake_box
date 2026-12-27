import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p298_0 : List Key := [(2997467933271445643, 0, 22, 55)]
theorem checked298_0 : p298_0.all (fun (_,x,y,z) => !possible 2997467933271445643 x y z) = true := by decide +kernel
def p298_1 : List Key := [(2997467933271445643, 0, 55, 22), (2997467933271445643, 22, 0, 34)]
theorem checked298_1 : p298_1.all (fun (_,x,y,z) => !possible 2997467933271445643 x y z) = true := by decide +kernel
def p298_2 : List Key := [(2997467933271445643, 22, 34, 0), (2997467933271445643, 34, 22, 55)]
theorem checked298_2 : p298_2.all (fun (_,x,y,z) => !possible 2997467933271445643 x y z) = true := by decide +kernel
def p298_3 : List Key := [(2997467933271445643, 34, 55, 22), (2997467933271445643, 55, 0, 34)]
theorem checked298_3 : p298_3.all (fun (_,x,y,z) => !possible 2997467933271445643 x y z) = true := by decide +kernel
def p298_4 : List Key := [(2997467933271445643, 55, 34, 0)]
theorem checked298_4 : p298_4.all (fun (_,x,y,z) => !possible 2997467933271445643 x y z) = true := by decide +kernel
theorem pass298 : accepted 2997467933271445643 2382726583929589899 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2997467933271445643 2382726583929589899 = p298_0 ++ p298_1 ++ p298_2 ++ p298_3 ++ p298_4 from by decide +kernel]
  simp only [List.all_append,checked298_0,checked298_1,checked298_2,checked298_3,checked298_4,Bool.and_self]
theorem donor298 {s x y z : Nat} (mark : Marked 24 s 2997467933271445643 x y z) :
    LightExcluded s 24 2997467933271445643 x y z := applyCheck pass298 mark
#print axioms donor298
end C24Far
