import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p100_0 : List Key := [(263828298743976075, 0, 48, 51)]
theorem checked100_0 : p100_0.all (fun (_,x,y,z) => !possible 263828298743976075 x y z) = true := by decide +kernel
def p100_1 : List Key := [(263828298743976075, 0, 51, 48), (263828298743976075, 12, 48, 51)]
theorem checked100_1 : p100_1.all (fun (_,x,y,z) => !possible 263828298743976075 x y z) = true := by decide +kernel
def p100_2 : List Key := [(263828298743976075, 12, 51, 48), (263828298743976075, 48, 0, 12)]
theorem checked100_2 : p100_2.all (fun (_,x,y,z) => !possible 263828298743976075 x y z) = true := by decide +kernel
def p100_3 : List Key := [(263828298743976075, 48, 12, 0), (263828298743976075, 51, 0, 12)]
theorem checked100_3 : p100_3.all (fun (_,x,y,z) => !possible 263828298743976075 x y z) = true := by decide +kernel
def p100_4 : List Key := [(263828298743976075, 51, 12, 0)]
theorem checked100_4 : p100_4.all (fun (_,x,y,z) => !possible 263828298743976075 x y z) = true := by decide +kernel
theorem pass100 : accepted 263828298743976075 2622787723 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263828298743976075 2622787723 = p100_0 ++ p100_1 ++ p100_2 ++ p100_3 ++ p100_4 from by decide +kernel]
  simp only [List.all_append,checked100_0,checked100_1,checked100_2,checked100_3,checked100_4,Bool.and_self]
theorem donor100 {s x y z : Nat} (mark : Marked 24 s 263828298743976075 x y z) :
    LightExcluded s 24 263828298743976075 x y z := applyCheck pass100 mark
#print axioms donor100
end C24Far
