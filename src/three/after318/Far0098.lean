import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p98_0 : List Key := [(263828296596500619, 0, 48, 51)]
theorem checked98_0 : p98_0.all (fun (_,x,y,z) => !possible 263828296596500619 x y z) = true := by decide +kernel
def p98_1 : List Key := [(263828296596500619, 0, 51, 48)]
theorem checked98_1 : p98_1.all (fun (_,x,y,z) => !possible 263828296596500619 x y z) = true := by decide +kernel
def p98_2 : List Key := [(263828296596500619, 27, 48, 51)]
theorem checked98_2 : p98_2.all (fun (_,x,y,z) => !possible 263828296596500619 x y z) = true := by decide +kernel
def p98_3 : List Key := [(263828296596500619, 27, 51, 48)]
theorem checked98_3 : p98_3.all (fun (_,x,y,z) => !possible 263828296596500619 x y z) = true := by decide +kernel
def p98_4 : List Key := [(263828296596500619, 48, 0, 27), (263828296596500619, 48, 27, 0), (263828296596500619, 51, 0, 27)]
theorem checked98_4 : p98_4.all (fun (_,x,y,z) => !possible 263828296596500619 x y z) = true := by decide +kernel
def p98_5 : List Key := [(263828296596500619, 51, 27, 0)]
theorem checked98_5 : p98_5.all (fun (_,x,y,z) => !possible 263828296596500619 x y z) = true := by decide +kernel
theorem pass98 : accepted 263828296596500619 475312267 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263828296596500619 475312267 = p98_0 ++ p98_1 ++ p98_2 ++ p98_3 ++ p98_4 ++ p98_5 from by decide +kernel]
  simp only [List.all_append,checked98_0,checked98_1,checked98_2,checked98_3,checked98_4,checked98_5,Bool.and_self]
theorem donor98 {s x y z : Nat} (mark : Marked 24 s 263828296596500619 x y z) :
    LightExcluded s 24 263828296596500619 x y z := applyCheck pass98 mark
#print axioms donor98
end C24Far
