import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p239_0 : List Key := [(1759248721662755979, 0, 25, 37), (1759248721662755979, 0, 37, 25), (1759248721662755979, 25, 0, 34)]
theorem checked239_0 : p239_0.all (fun (_,x,y,z) => !possible 1759248721662755979 x y z) = true := by decide +kernel
def p239_1 : List Key := [(1759248721662755979, 25, 34, 0), (1759248721662755979, 34, 25, 37), (1759248721662755979, 34, 37, 25)]
theorem checked239_1 : p239_1.all (fun (_,x,y,z) => !possible 1759248721662755979 x y z) = true := by decide +kernel
def p239_2 : List Key := [(1759248721662755979, 37, 0, 34)]
theorem checked239_2 : p239_2.all (fun (_,x,y,z) => !possible 1759248721662755979 x y z) = true := by decide +kernel
def p239_3 : List Key := [(1759248721662755979, 37, 34, 0)]
theorem checked239_3 : p239_3.all (fun (_,x,y,z) => !possible 1759248721662755979 x y z) = true := by decide +kernel
theorem pass239 : accepted 1759248721662755979 18014690638873739 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1759248721662755979 18014690638873739 = p239_0 ++ p239_1 ++ p239_2 ++ p239_3 from by decide +kernel]
  simp only [List.all_append,checked239_0,checked239_1,checked239_2,checked239_3,Bool.and_self]
theorem donor239 {s x y z : Nat} (mark : Marked 24 s 1759248721662755979 x y z) :
    LightExcluded s 24 1759248721662755979 x y z := applyCheck pass239 mark
#print axioms donor239
end C24Far
